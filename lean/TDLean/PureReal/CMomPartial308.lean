/-
  TDLean.PureReal.CMomPartial308 -- **H328: the first moment from a partial list of zeros, with no axioms at all** (the parts of `TDLean.Constructive.CxMomPartial` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave428.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTuringList308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

theorem Lv0 (K : Nat) : Lv 0 K + 1 = K + 1 := by rw [Lv_succ]; exact pw32_zero K

/-- **The first moment from a partial list**: `n = k + m`, and `Re M₁` lies in the moment box of the `m` unlisted
  zeros, shifted by the listed ones. -/
theorem mom_partial {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K B0 : Nat}
    (hx0 : Q.Le (Q.abs x0) (qn B0)) (hy0 : Q.Le (Q.abs y0) (qn B0))
    (hin : ∀ z, r.In z → R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (K + 1) * invSucc 7))) {A : Nat}
    (c0 : C) {Bc : Nat} (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) (k : Nat) {F F' : C → C} (hF : HoloR r F F')
    (hB : HoloR (bigSq x0 y0 (4 * pw32 k K - 1)) F F') (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < k → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < k → j < k → i ≠ j → R.Le (R.ofQ (invSucc A)) (n1 ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r F c) {n : Nat} (hn : Eqv (windI hF (mK c) hM) (c2pi * ofR (R.ofQ (qn n)))) :
    ∃ m : Nat, n = k + m ∧
      R.Le ((c2pi * sumZ c0 zs k).re + momLo r c0 m) (wind1 hF (mK c) hM c0 hc).re ∧
      R.Le (wind1 hF (mK c) hM c0 hc).re ((c2pi * sumZ c0 zs k).re + momHi r c0 m) := by
  have hin4 : ∀ z, r.In z → R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (K + 1) * invSucc 3)) := fun z hz =>
    R.le_trans (hin z hz) (R.ofQ_le (q_geo3 K))
  obtain ⟨G, G', hG, hGB, cG, lG, hw, hw1⟩ := wind1_iter2 hM hM1 hin4 (A := A) c0 hc k hF hB zs h0s hap hlow
  have hinL : ∀ z, r.In z → R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (Lv 0 K + 1) * invSucc 7)) := by
    rw [Lv0]; exact hin
  have hinL4 : ∀ z, r.In z → R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (Lv 0 K + 1) * invSucc 3)) := by
    rw [Lv0]; exact hin4
  obtain ⟨m, hm⟩ := wind_nonneg hG hGB hinL4 (hsub_sq x0 y0 0 K) (E' := 2 * (2 * (2 * cG + 1) + 1) + 1)
    (Nat.le_refl _) hM hM1 lG
  have hGm : Eqv (windI hG (mK cG) hM) (c2pi * ofR (R.ofQ (qn m))) :=
    eqv_trans (windI_mod hG (c := cG) (E1 := 2 * (2 * cG + 1) + 1) (E2 := 2 * (2 * (2 * cG + 1) + 1) + 1)
      (Nat.le_refl _) (ms_le _) hM lG) hm
  have hnk : n = k + m := by
    have hx := eqv_trans (eqv_symm hn) (eqv_trans hw (eqv_trans (add_respects (eqv_refl _) hGm)
      (eqv_trans (eqv_symm (mul_add _ _ _)) (mul_respects (eqv_refl _) (ofR_mq_add k m)))))
    have h1 : R.Le (n1 (c2pi * ofR (R.ofQ (qn n)) +
        -(c2pi * ofR (R.ofQ (qn (m + k)))))) (R.ofQ 1) :=
      R.le_trans (R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects hx (eqv_refl _)) (sub_self_zero _))))
        (R.ofQ_le (by decide))
    have h2 : n = m + k := int_close (n := Z.ofNat n) (k := Z.ofNat (m + k)) h1
    exact h2.trans (Nat.add_comm m k)
  obtain ⟨lo, hi⟩ := mom_sand hGB (ctr x0 y0) (Lv 0 K) (hsub_sq x0 y0 0 K) (bigSq_bd hx0 hy0 _) hG hinL hM hM1 lG hGm c0 hc
  refine ⟨m, hnk, R.le_trans (R.add_le_add (R.le_refl _) lo) (R.le_of_eqv (R.eqv_symm hw1.1)),
    R.le_trans (R.le_of_eqv hw1.1) (R.add_le_add (R.le_refl _) hi)⟩

theorem cmompa_re1 (v0 v1 y : Q) (m : Nat) :
    Q.Eqv ((v0) + ((qn m) * (((2) * (v1)) * ((y) + (-(y)))))) (v0) := by pring

theorem top_lo_alg (S : R) (m : Nat) (y : Q) :
    R.Eqv (S + R.ofQ (qn m) * ((R.ofQ 2 * R.pi) * (R.ofQ y + -R.ofQ y))) S :=
  RE.eqv [S, R.pi] (e1 := .add (.var 0) (.mul (.const (qn m)) (.mul (.mul (.const 2) (.var 1)) (.add (.const y) (.neg (.const y))))))
    (e2 := .var 0) fun v => cmompa_re1 (v 0) (v 1) y m

theorem sumZ_re_top {r : Rct} {M : Nat} (a b : Q) (zs : Nat → ZPt r M) (k : Nat) :
    R.Eqv (c2pi * sumZ (ctr a b) zs k).re (R.ofQ 2 * R.pi * sumH (R.ofQ b) zs k) := by
  refine R.eqv_trans (c2pi_mul_re _) ?_
  refine R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) (sumZ_im _ zs k))) ?_
  exact RE.eqvQ [R.pi, sumH (R.ofQ b) zs k] (e1 := .neg (.mul (.mul (.const 2) (.var 0)) (.neg (.var 1))))
    (e2 := .mul (.mul (.const 2) (.var 0)) (.var 1)) (by decide +kernel)

/-- **Turing's one-sided inequality**: with the centre on the top edge,
  `2π Σᵢ (y₂ − γᵢ) ≤ Re M₁ ≤ 2π Σᵢ (y₂ − γᵢ) + (n − k) · 2π(y₂ − y₁)` for any `k` listed zeros out of `n`. -/
theorem mom_partial_top {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K B0 : Nat}
    (hx0 : Q.Le (Q.abs x0) (qn B0)) (hy0 : Q.Le (Q.abs y0) (qn B0))
    (hin : ∀ z, r.In z → R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (K + 1) * invSucc 7))) {A : Nat}
    (a : Q) {Bc : Nat} (hc : R.Le (n1 (ctr a r.y2)) (R.ofQ (qn Bc))) (k : Nat) {F F' : C → C} (hF : HoloR r F F')
    (hB : HoloR (bigSq x0 y0 (4 * pw32 k K - 1)) F F') (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < k → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < k → j < k → i ≠ j → R.Le (R.ofQ (invSucc A)) (n1 ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r F c) {n : Nat} (hn : Eqv (windI hF (mK c) hM) (c2pi * ofR (R.ofQ (qn n)))) :
    ∃ m : Nat, n = k + m ∧
      R.Le (R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs k) (wind1 hF (mK c) hM (ctr a r.y2) hc).re ∧
      R.Le (wind1 hF (mK c) hM (ctr a r.y2) hc).re
        (R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs k + R.ofQ (qn m) * ((R.ofQ 2 * R.pi) * (R.ofQ r.y2 + -R.ofQ r.y1))) := by
  obtain ⟨m, hnk, lo, hi⟩ := mom_partial hM hM1 hx0 hy0 hin (A := A) (ctr a r.y2) hc k hF hB zs h0s hap hlow hn
  have e := sumZ_re_top a r.y2 zs k
  refine ⟨m, hnk, R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (top_lo_alg _ m r.y2) e))) lo,
    R.le_trans hi (R.le_of_eqv (R.add_respects e (R.eqv_refl _)))⟩

end C

end TDLean.PureReal
