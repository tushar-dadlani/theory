/-
  TDLean.Constructive.CxMomPartial -- **the first moment from a partial list of zeros** (W645, Turing's bound TB5, part 32).

  Setting of `Cx.wind1_exact`, with `r` inside `‖z − c‖ ≤ (K+1)/8`: `F` has winding number `n` around `∂r` and `k`
  listed apart zeros `z₁, …, z_k` in `r` (not necessarily all of them). Dividing them out (`Cx.wind1_iter2`) leaves a
  quotient `G` with winding number `m : Nat` (`Cx.wind_nonneg`), `n = k + m`, and the sandwich (`Cx.mom_sand`) applies
  to `G`: **`Re 2πi Σ (zᵢ − c₀) + 2πm(Im c₀ − y₂) ≤ Re ∮ (z − c₀) F'/F ≤ Re 2πi Σ (zᵢ − c₀) + 2πm(Im c₀ − y₁)`**
  (`Cx.mom_partial`). With `c₀` on the top edge (`Cx.mom_partial_top`):
  **`2π Σᵢ (y₂ − γᵢ) ≤ Re M₁ ≤ 2π Σᵢ (y₂ − γᵢ) + 2π (n − k)(y₂ − y₁)`** — the unknown zeros can only add, by at most
  `(y₂ − y₁)` each. This is the one-sided inequality Turing's method needs.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMomSand
import TDLean.Constructive.CxTuringList

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem Lv0 (K : Nat) : Lv 0 K + 1 = K + 1 := by rw [Lv_succ]; unfold pw32; simp

/-- **The first moment from a partial list**: `n = k + m`, and `Re M₁` lies in the moment box of the `m` unlisted
  zeros, shifted by the listed ones. -/
theorem mom_partial {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K B0 : Nat}
    (hx0 : Q.Le (Q.abs x0) (mq B0)) (hy0 : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 7))) {A : Nat}
    (c0 : Cx) {Bc : Nat} (hc : R.Le (norm c0) (R.ofQ (mq Bc))) (k : Nat) {F F' : Cx → Cx} (hF : HoloR r F F')
    (hB : HoloR (bigSq x0 y0 (4 * pw32 k K - 1)) F F') (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < k → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < k → j < k → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r F c) {n : Nat} (hn : Eqv (windI hF (mK c) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    ∃ m : Nat, n = k + m ∧
      R.Le ((c2pi * sumZ c0 zs k).re + momLo r c0 m) (wind1 hF (mK c) hM c0 hc).re ∧
      R.Le (wind1 hF (mK c) hM c0 hc).re ((c2pi * sumZ c0 zs k).re + momHi r c0 m) := by
  have hin4 : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3)) := fun z hz =>
    R.le_trans (hin z hz) (R.ofQ_le (q_geo3 K))
  obtain ⟨G, G', hG, hGB, cG, lG, hw, hw1⟩ := wind1_iter2 hM hM1 hin4 (A := A) c0 hc k hF hB zs h0s hap hlow
  have hinL : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Lv 0 K + 1) * invSucc 7)) := by
    rw [Lv0]; exact hin
  have hinL4 : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Lv 0 K + 1) * invSucc 3)) := by
    rw [Lv0]; exact hin4
  obtain ⟨m, hm⟩ := wind_nonneg hG hGB hinL4 (hsub_sq x0 y0 0 K) (E' := 2 * (2 * (2 * cG + 1) + 1) + 1)
    (Nat.le_refl _) hM hM1 lG
  have hGm : Eqv (windI hG (mK cG) hM) (c2pi * ofR (R.ofQ (mq m))) :=
    eqv_trans (windI_mod hG (c := cG) (E1 := 2 * (2 * cG + 1) + 1) (E2 := 2 * (2 * (2 * cG + 1) + 1) + 1)
      (Nat.le_refl _) (by omega) hM lG) hm
  have hnk : n = k + m := by
    have hx := eqv_trans (eqv_symm hn) (eqv_trans hw (eqv_trans (add_respects (eqv_refl _) hGm)
      (eqv_trans (eqv_symm (mul_add _ _ _)) (mul_respects (eqv_refl _) (ofR_mq_add k m)))))
    have h1 : R.Le (norm (c2pi * ofR (R.ofQ (ofInt ((n : Nat) : Int))) +
        -(c2pi * ofR (R.ofQ (ofInt (((m + k : Nat)) : Int)))))) (R.ofQ 1) :=
      R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects hx (eqv_refl _)) (sub_self_zero _))))
        (R.ofQ_le (by unfold Q.Le; decide))
    have := int_close h1
    omega
  obtain ⟨lo, hi⟩ := mom_sand hGB (ctr x0 y0) (Lv 0 K) (hsub_sq x0 y0 0 K) (bigSq_bd hx0 hy0 _) hG hinL hM hM1 lG hGm c0 hc
  refine ⟨m, hnk, R.le_trans (R.add_le_add (R.le_refl _) lo) (R.le_of_eqv (R.eqv_symm hw1.1)),
    R.le_trans (R.le_of_eqv hw1.1) (R.add_le_add (R.le_refl _) hi)⟩

theorem top_lo_alg (S : R) (m : Nat) (y : Q) :
    R.Eqv (S + R.ofQ (mq m) * ((R.ofQ 2 * R.pi) * (R.ofQ y + -R.ofQ y))) S :=
  RE.eqv [S, R.pi] (e1 := .add (.var 0) (.mul (.const (mq m)) (.mul (.mul (.const 2) (.var 1)) (.add (.const y) (.neg (.const y))))))
    (e2 := .var 0) fun v => by qringc

theorem sumZ_re_top {r : Rct} {M : Nat} (a b : Q) (zs : Nat → ZPt r M) (k : Nat) :
    R.Eqv (c2pi * sumZ (ctr a b) zs k).re (R.ofQ 2 * R.pi * sumH (R.ofQ b) zs k) := by
  refine R.eqv_trans (c2pi_mul_re _) ?_
  refine R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) (sumZ_im _ zs k))) ?_
  exact RE.eqv [R.pi, sumH (R.ofQ b) zs k] (e1 := .neg (.mul (.mul (.const 2) (.var 0)) (.neg (.var 1))))
    (e2 := .mul (.mul (.const 2) (.var 0)) (.var 1)) fun v => by qringc

/-- **Turing's one-sided inequality**: with the centre on the top edge,
  `2π Σᵢ (y₂ − γᵢ) ≤ Re M₁ ≤ 2π Σᵢ (y₂ − γᵢ) + (n − k) · 2π(y₂ − y₁)` for any `k` listed zeros out of `n`. -/
theorem mom_partial_top {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K B0 : Nat}
    (hx0 : Q.Le (Q.abs x0) (mq B0)) (hy0 : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 7))) {A : Nat}
    (a : Q) {Bc : Nat} (hc : R.Le (norm (ctr a r.y2)) (R.ofQ (mq Bc))) (k : Nat) {F F' : Cx → Cx} (hF : HoloR r F F')
    (hB : HoloR (bigSq x0 y0 (4 * pw32 k K - 1)) F F') (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < k → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < k → j < k → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r F c) {n : Nat} (hn : Eqv (windI hF (mK c) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    ∃ m : Nat, n = k + m ∧
      R.Le (R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs k) (wind1 hF (mK c) hM (ctr a r.y2) hc).re ∧
      R.Le (wind1 hF (mK c) hM (ctr a r.y2) hc).re
        (R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs k + R.ofQ (mq m) * ((R.ofQ 2 * R.pi) * (R.ofQ r.y2 + -R.ofQ r.y1))) := by
  obtain ⟨m, hnk, lo, hi⟩ := mom_partial hM hM1 hx0 hy0 hin (A := A) (ctr a r.y2) hc k hF hB zs h0s hap hlow hn
  have e := sumZ_re_top a r.y2 zs k
  refine ⟨m, hnk, R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (top_lo_alg _ m r.y2) e))) lo,
    R.le_trans hi (R.le_of_eqv (R.add_respects e (R.eqv_refl _)))⟩

end Cx

end TDLean.Constructive
