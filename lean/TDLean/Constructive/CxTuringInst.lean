/-
  TDLean.Constructive.CxTuringInst -- **Turing's bound in moment form, instantiated** (W636, Turing's bound TB5, part 23).

  The algebra `Cx.turing_moment_bd` (W634) fed with the actual side identities, on three rectangles:
  * Turing's rectangle `r = [x₁, x₂] × [y₁, y₂]` with `x₁ + x₂ = ½`, for `ξ` (`Cx.wind1_re_xi_half`, centre `¼ + iy₂`);
  * its right half `rHalf = [¼, x₂] × [y₁, y₂]`, for the zero-free `G` (`Cx.wind1_re_G`, its critical-line side by parts
    `Cx.lft_ibp`, its bottom side `Cx.gbot_im`);
  * the box below `rLow = [x₁, x₂] × [−y₁, y₁]`, whose zero count `N` is the bottom side of `ξ` (`Cx.bottom_count`).
  Result (`Cx.turing_moment_inst`): **`N` is an integer with `∮_{rLow} ξ'/ξ = 2πi N`, and**

    **`|Re M₁ − 2∫_{y₁}^{y₂} Θ − (y₂ − y₁)(π − Nπ)| ≤ 2|Z_T| + 2|Z_B| + (y₂ − y₁) · 2 · 4/2^n + 2|W|`**,

  where `M₁ = ∮_{∂r} (w − ¼ − iy₂) ξ'/ξ`, `Θ = Im L₋ᵢ(¼ + it)` (`Cx.lftTheta`), `Z_T`, `Z_B` are the differences of the
  `log|·|`-integrals of `ξ` and `G` along the top and bottom sides (that is, `∫ log|ζ(2w)|` there), `W` the difference
  of the weighted right sides, and `arg ζ` at the right end of the bottom side is bounded by `4/2^n` (`Cx.zlogR_im_small`)
  far to the right. Every term on the right is `O(log T)` or smaller (`Cx.side_zlow_bd`, `Cx.side_zfar_bd`,
  `Cx.rgt_weighted_bd`), which is the next step.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGamBot
import TDLean.Constructive.CxRgtFold
import TDLean.Constructive.CxXiHalf
import TDLean.Constructive.CxArgSmall
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

theorem q_neg_lt0 {a : Q} (h : Q.Lt 0 a) : Q.Lt (-a) 0 := by
  unfold Q.Lt at *
  change (0 : Int) * a.den < a.num * 1 at h
  change -a.num * 1 < 0 * a.den
  rw [Int.zero_mul, Int.mul_one] at *
  exact Int.neg_neg_of_pos h

theorem q_neg_lt_self {a : Q} (h : Q.Lt 0 a) : Q.Lt (-a) a := by
  unfold Q.Lt at *
  change (0 : Int) * a.den < a.num * 1 at h
  rw [Int.zero_mul, Int.mul_one] at h
  change -a.num * a.den < a.num * a.den
  exact Int.mul_lt_mul_of_pos_right (Int.lt_trans (Int.neg_neg_of_pos h) h) a.den_pos_int

theorem q_neg_add (a : Q) : Q.Eqv (-a + a) 0 := by
  unfold Q.Eqv; simp only [Q.add_num, Q.add_den, Q.neg_num, Q.neg_den]
  change (-a.num * a.den + a.num * a.den) * 1 = 0 * ((a.den * a.den : Nat) : Int)
  iring

theorem q5_le_q3 : Q.Le (invSucc (2 * 2 + 1)) (invSucc 3) := by unfold Q.Le; decide

/-- The right half `[¼, x₂] × [y₁, y₂]` of Turing's rectangle (for `G`). -/
abbrev rHalf (r : Rct) (h : Q.Lt (invSucc 3) r.x2) : Rct := ⟨invSucc 3, r.x2, r.y1, r.y2, h, r.hy⟩

/-- The box `[x₁, x₂] × [−y₁, y₁]` below Turing's rectangle. -/
abbrev rLow (r : Rct) (h : Q.Lt 0 r.y1) : Rct := ⟨r.x1, r.x2, -r.y1, r.y1, r.hx, q_neg_lt_self h⟩

theorem rHalf_bd {r : Rct} {M : Nat} (hM : r.Bd M) (h4M : Q.Le (Q.abs (invSucc 3)) (mq M))
    (h : Q.Lt (invSucc 3) r.x2) : (rHalf r h).Bd M := ⟨h4M, hM.x2, hM.y1, hM.y2⟩

theorem rLow_bd {r : Rct} {M : Nat} (hM : r.Bd M) (h : Q.Lt 0 r.y1) : (rLow r h).Bd M :=
  ⟨hM.x1, hM.x2, Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) hM.y1, hM.y1⟩

theorem tm_sub_split (a b : R) : R.Eqv a (b + (a + -b)) :=
  RE.eqv [a, b] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qringc

/-- **Turing's bound in moment form, instantiated.** -/
theorem turing_moment_inst {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hx1 : Q.Lt r.x1 (invSucc 3)) (hx2 : Q.Lt (invSucc 3) r.x2)
    (h4M : Q.Le (Q.abs (invSucc 3)) (mq M)) (hy0 : Q.Lt 0 r.y1)
    {c : Nat} (hlow : BdLowF r Xi c) (hlowl : BdLowF (rLow r hy0) Xi c)
    (hlowR : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp r.x2 0 r.y1 t))))
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZx : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2))
    {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2))
    {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs (invSucc 3)) (mq Ba)) (hb0 : Q.Le (Q.abs r.y2) (mq Bb))
    (hc : R.Le (norm (ctr (invSucc 3) r.y2)) (R.ofQ (mq Bc)))
    {j S K : Nat} {rC rB : Rct} (hC : ∀ w, rC.In w → GD j S w) {m m' : Nat}
    (hsubB : ∀ z, rB.In z → ∀ w, DB z m w → rC.In w)
    (hsubR : ∀ z, (rHalf r hx2).In z → ∀ w, DB z m' w → rB.In w)
    (hxK : Q.Le r.x2 (mq K)) (hy2 : Q.Le (mq 2) r.y1)
    {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1)
    {jw Sw kw ew Sw' : Nat} (hS1 : 1 ≤ Sw) (hSw : 1 ≤ Sw')
    (hw : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → FD (2 * jw + 1) Sw kw (hp r.y1 (invSucc 3) r.x2 (R.ofQ s)))
    (hw2 : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → LD ew Sw' (-cI * (hp r.y1 (invSucc 3) r.x2 (R.ofQ s) + -hf)))
    (hwZ : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 →
      R.Le (R.ofQ (mq Z0)) (norm (hp r.y1 (invSucc 3) r.x2 (R.ofQ s))))
    {ωB ωB' ωT ωT' ωR ωL ωIB ωIB' ωIT ωIT' : Nat → Nat}
    (hUB : R.UCOn (sideUs Xi r r.y1 c) M ωB) (hUB' : R.UCOn (sideUs Xi r r.y1 c) (M + 1) ωB')
    (hUT : R.UCOn (sideUs Xi r r.y2 c) M ωT) (hUT' : R.UCOn (sideUs Xi r r.y2 c) (M + 1) ωT')
    (hWR : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF Xi Xid (mK c) (vp r.x2 r.y1 r.y2 t)).re) M ωR)
    (hWL : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF Xi Xid (mK c) (vp r.x1 r.y1 r.y2 t)).re) M ωL)
    (hIB : UCI (fun t => wF Xi Xid (mK c) (hp r.y1 r.x1 r.x2 t)) M ωIB)
    (hIB' : UCI (fun t => wF Xi Xid (mK c) (hp r.y1 r.x1 r.x2 t)) (M + 1) ωIB')
    (hIT : UCI (fun t => wF Xi Xid (mK c) (hp r.y2 r.x1 r.x2 t)) M ωIT)
    (hIT' : UCI (fun t => wF Xi Xid (mK c) (hp r.y2 r.x1 r.x2 t)) (M + 1) ωIT')
    {γB γT γR γL γIB γIT : Nat → Nat}
    (gUB : R.UCOn (sideUs (GmT hC) (rHalf r hx2) r.y1 (gfLowC S K)) M γB)
    (gUT : R.UCOn (sideUs (GmT hC) (rHalf r hx2) r.y2 (gfLowC S K)) M γT)
    (gWR : R.UCOn (fun t => (t + -R.ofQ r.y2) *
      (wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (vp r.x2 r.y1 r.y2 t)).re) M γR)
    (gWL : R.UCOn (fun t => (t + -R.ofQ r.y2) *
      (wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (vp (invSucc 3) r.y1 r.y2 t)).re) M γL)
    (gIB : UCI (fun t => wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (hp r.y1 (invSucc 3) r.x2 t)) M γIB)
    (gIT : UCI (fun t => wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (hp r.y2 (invSucc 3) r.x2 t)) M γIT) :
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧
      R.Le (R.abs ((wind1 (xiHolo hM) (mK c) hM (ctr (invSucc 3) r.y2) hc).re +
          -(R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 +
            R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) +
          -((R.ofQ r.y2 + -R.ofQ r.y1) * ((R.piHalf + R.piHalf) + -(R.ofQ (ofInt N) * R.pi)))))
        ((((R.abs (R.integral hUT h4M hM.x2 + -R.integral gUT h4M hM.x2) +
              R.abs (R.integral hUT h4M hM.x2 + -R.integral gUT h4M hM.x2)) +
            (R.abs (R.integral hUB h4M hM.x2 + -R.integral gUB h4M hM.x2) +
              R.abs (R.integral hUB h4M hM.x2 + -R.integral gUB h4M hM.x2))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) +
            R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (R.abs (R.integral hWR hM.y1 hM.y2 + -R.integral gWR hM.y1 hM.y2) +
            R.abs (R.integral hWR hM.y1 hM.y2 + -R.integral gWR hM.y1 hM.y2))) := by
  have hMG := rHalf_bd hM h4M hx2
  have hMl := rLow_bd hM hy0
  have h0 : Q.Le (Q.abs 0) (mq M) := zero_abs_le M
  have hsub := rsub_C hsubB hsubR
  have hlG := gf_low_r hC hsubB hsubR (Q.le_refl _) hxK hy2
  obtain ⟨N, hN, hB⟩ := bottom_count hMl hM1 c hlowl h4M hx1 hx2 hx (q_neg_add r.y1) (Q.eqv_refl _) (q_neg_lt0 hy0)
    hy0 h0 hlowR h14 hk he hZx hσ
  refine ⟨N, hN, ?_⟩
  have h1 := wind1_re_xi_half hM hx hx1 hx2 h4M hlow ha0 hb0 hc hUB hUB' hUT hUT' hWR hWL hIB hIB' hIT hIT'
  have h2 := wind1_re_G hC hsubB hsubR (Q.le_refl _) hxK hy2 hMG hM1 ha0 hb0 hc gUB gUT gWR gWL gIB gIT
  have hL := lft_ibp hC hsub hMG q5_le_q3 hkG heG hZy (2 * (2 * gfLowC S K + 1) + 1) hM1 (Nat.le_refl _) hlG hb0 gWL
  have hG := gbot_im hC hsub hMG hM1 hlG gIB q5_le_q3 hkG heG hZy hS1 hSw hw hw2 hwZ
    (eqv_symm (vp_hp_eqv (Q.le_of_lt hy0) (Q.le_refl _) (Q.le_of_lt hx2) (Q.le_refl _)))
    ⟨(vp_FD (r := topHalf (rLow r hy0) hy0) ⟨hMl.x1, hMl.x2, h0, hMl.y2⟩ hMl.x2 h14 hk (Q.le_of_lt hy0) (Q.le_refl _)).1,
      (vp_FD (r := topHalf (rLow r hy0) hy0) ⟨hMl.x1, hMl.x2, h0, hMl.y2⟩ hMl.x2 h14 hk (Q.le_of_lt hy0)
        (Q.le_refl _)).2.1⟩
    (vp_LD1 (r := topHalf (rLow r hy0) hy0) ⟨hMl.x1, hMl.x2, h0, hMl.y2⟩ hMl.x2 he (Q.le_of_lt hy0) (Q.le_refl _))
    (vp_Z hZx)
  have eB : Eqv (rTopR ((xiHolo hMl).ucs (2 * (2 * c + 1) + 1 + 1)).2 hMl h4M) (intI _ hIB h4M hM.x2) :=
    intI_congr _ _ _ _ _ _ fun _ => eqv_refl _
  have hB' := R.eqv_trans hB (R.add_respects (R.eqv_refl _) (R.neg_respects (R.add_respects eB.2 eB.2)))
  have hT := turing_moment_bd (wind1 (xiHolo hM) (mK c) hM (ctr (invSucc 3) r.y2) hc).re
    (R.integral hUB h4M hM.x2) (R.integral hUT h4M hM.x2) (intI _ hIB h4M hM.x2).im (intI _ hIT h4M hM.x2).im
    (R.integral hWR hM.y1 hM.y2) (R.integral gUB h4M hM.x2) (R.integral gUT h4M hM.x2) (intI _ gIB h4M hM.x2).im
    (intI _ gIT h4M hM.x2).im (R.integral gWR hM.y1 hM.y2) (R.integral gWL hM.y1 hM.y2)
    (R.integral hUB h4M hM.x2 + -R.integral gUB h4M hM.x2) (R.integral hUT h4M hM.x2 + -R.integral gUT h4M hM.x2)
    (R.integral hWR hM.y1 hM.y2 + -R.integral gWR hM.y1 hM.y2)
    (lftTheta hMG q5_le_q3 hkG heG hZy (R.ofQ r.y1)) (lftTheta hMG q5_le_q3 hkG heG hZy (R.ofQ r.y2))
    (R.integral (lftTheta_uc hMG q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) _ _ (R.ofQ (ofInt N) * R.pi) R.piHalf
    (R.ofQ r.y1) (R.ofQ r.y2) h1 h2 (tm_sub_split _ _) (tm_sub_split _ _)
    (tm_sub_split _ _) hL hB' hG (R.ofQ_le (Q.le_of_lt r.hy))
  have hz := zlogR_im_small (r := topHalf (rLow r hy0) hy0) ⟨hMl.x1, hMl.x2, h0, hMl.y2⟩ h14 hk hσ hn hσn r.y1
    (Q.le_of_lt hy0) (Q.le_refl _)
  have hd : R.Le (R.ofQ 0) (R.ofQ r.y2 + -R.ofQ r.y1) := R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ r.y1] (e1 := .const 0)
    (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qringc)) (R.add_le_add (R.ofQ_le (Q.le_of_lt r.hy)) (R.le_refl _))
  exact R.le_trans hT (R.add_le_add (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' hd (R.add_le_add hz hz)))
    (R.le_refl _))

end Cx

end TDLean.Constructive
