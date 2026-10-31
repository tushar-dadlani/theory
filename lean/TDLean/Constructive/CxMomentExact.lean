/-
  TDLean.Constructive.CxMomentExact -- **the exact first moment of the zeros** (W605, Turing's bound TB1c, done).

  In the setting of `Cx.wind_ge` / `Cx.wind1_iter` (`n` apart zeros `zᵢ` of `F` inside `r`, `F` holomorphic on the big square):
  * **`Cx.wind1_iter2`**: the iteration now also returns `∮ F'/F = 2πi·n + ∮ G'/G` for the quotient `G` by the `n` linear
    factors, and `G` holomorphic on the big square of the last level;
  * **`Cx.wind1_mod`**: the weighted integral does not depend on the kernel index (as `Cx.windI_mod`);
  * **`Cx.wind1_exact`**: **if `∮ F'/F = 2πi·n` -- the count equals the number of listed zeros -- then
    `∮_{∂r} (z − c₀) F'/F dz = 2πi Σ_{i<n} (zᵢ − c₀)`.** The quotient then has winding number `0`, so it is bounded below on
    all of `r` (`Cx.wind_zero_low`, W604), and its weighted integral vanishes (`Cx.wind1_zero`, W602).
  For `ξ` on a symmetric rectangle, the imaginary part with `c₀` on the line is `2π Σ (γᵢ − t₀)`: the quantity Littlewood's
  lemma and Turing's method integrate.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWindZeroLow
import TDLean.Constructive.CxMomentZero

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem c2pi_succ_alg (n : Nat) (W : Cx) :
    Eqv (c2pi + (c2pi * ofR (R.ofQ (mq n)) + W)) (c2pi * ofR (R.ofQ (mq (n + 1))) + W) := by
  have h1 : Eqv (c2pi + (c2pi * ofR (R.ofQ (mq n)) + W)) (c2pi * ofR (R.ofQ (mq 1)) + (c2pi * ofR (R.ofQ (mq n)) + W)) :=
    add_respects c2pi_one (eqv_refl _)
  have h2 : Eqv (c2pi * ofR (R.ofQ (mq 1)) + (c2pi * ofR (R.ofQ (mq n)) + W))
      (c2pi * (ofR (R.ofQ (mq 1)) + ofR (R.ofQ (mq n))) + W) :=
    CE.eqv [c2pi, ofR (R.ofQ (mq 1)), ofR (R.ofQ (mq n)), W]
      (e1 := .add (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.var 2)) (.var 3)))
      (e2 := .add (.mul (.var 0) (.add (.var 1) (.var 2))) (.var 3)) (fun v => by cering) (fun v => by cering)
  exact eqv_trans h1 (eqv_trans h2 (add_respects (mul_respects (eqv_refl _) (ofR_mq_add 1 n)) (eqv_refl _)))

/-- **The iteration with the winding numbers.** -/
theorem wind1_iter2 {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat}
    (c0 : Cx) {Bc : Nat} (hc : R.Le (norm c0) (R.ofQ (mq Bc))) :
    ∀ (n : Nat) {F F' : Cx → Cx} (hF : HoloR r F F') (_hB : HoloR (bigSq x0 y0 (4 * pw32 n K - 1)) F F')
      (zs : Nat → ZPt r M) (_h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
      (_hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
      {c : Nat} (hlow : BdLowF r F c),
      ∃ (G G' : Cx → Cx) (hG : HoloR r G G') (_hGB : HoloR (bigSq x0 y0 (4 * pw32 0 K - 1)) G G') (cG : Nat)
        (_lG : BdLowF r G cG),
        Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)) + windI hG (2 * (2 * cG + 1) + 1 + 1) hM) ∧
        Eqv (wind1 hF (2 * (2 * c + 1) + 1 + 1) hM c0 hc)
          (c2pi * sumZ c0 zs n + wind1 hG (2 * (2 * cG + 1) + 1 + 1) hM c0 hc)
  | 0, F, F', hF, hB, _, _, _, c, hlow =>
    ⟨F, F', hF, hB, c, hlow, zero_sum_alg _, zero_sum_alg _⟩
  | n + 1, F, F', hF, hB, zs, h0s, hap, c, hlow => by
    have hin' := hin_lift hin (n + 1)
    have hsub' := hsub_sq x0 y0 (n + 1) K
    have h00 := h0s 0 (Nat.succ_pos n)
    have e1 := wind1_div hF hB hin' hsub' hM hM1 (zs 0).hz h00 (zs 0).hpx (zs 0).hpy (zs 0).hx1 (zs 0).hx2 (zs 0).hy1 (zs 0).hy2
      (zs 0).hδ (zs 0).hdc hlow c0 hc
    have ew := wind_div hF hB hin' hsub' hM hM1 (zs 0).hz h00 (zs 0).hpx (zs 0).hpy (zs 0).hx1 (zs 0).hx2 (zs 0).hy1 (zs 0).hy2
      (zs 0).hδ (zs 0).hdc hlow
    have hG := Gq_holo hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) (hin_sq x0 y0 n K)
    have h0s' : ∀ i, i < n → Eqv (Gq hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) (zs (i + 1)).z) (ofR (R.ofQ 0)) :=
      fun i hi => zero_of_mul_apart ⟨A, hap (i + 1) 0 (by omega) (Nat.succ_pos n) (Nat.succ_ne_zero i)⟩
        (eqv_trans (eqv_symm (Gq_eq hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) h00 (hin' _ (zs (i + 1)).hz)))
          (h0s (i + 1) (by omega)))
    have hap' : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs (i + 1)).z + -(zs (j + 1)).z)) :=
      fun i j hi hj hij => hap (i + 1) (j + 1) (by omega) (by omega) (by omega)
    have hlow' := Gq_low hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) hin' hM (zs 0).hz h00 hM1 hlow
    obtain ⟨G, G', hG2, hGB, cG, lG, hw, hw1⟩ := wind1_iter2 hM hM1 hin c0 hc n
      (Gq_holo hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) hin') hG (fun i => zs (i + 1)) h0s' hap' hlow'
    refine ⟨G, G', hG2, hGB, cG, lG, ?_, ?_⟩
    · exact eqv_trans ew (eqv_trans (add_respects (eqv_refl _) hw) (c2pi_succ_alg n _))
    · exact eqv_trans e1 (eqv_trans (add_respects (eqv_refl _) hw1) (sum_split_alg _ _ _))

/-- The weighted integral does not depend on the kernel index. -/
theorem wind1_mod {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') {c E1 E2 M : Nat} (h1 : 2 * (2 * c + 1) + 1 ≤ E1)
    (h2 : 2 * (2 * c + 1) + 1 ≤ E2) (hM : r.Bd M) (hlow : BdLowF r F c) (c0 : Cx) {Bc : Nat}
    (hc : R.Le (norm c0) (R.ofQ (mq Bc))) :
    Eqv (wind1 h (E1 + 1) hM c0 hc) (wind1 h (E2 + 1) hM c0 hc) :=
  have pt : ∀ z, R.Le (R.ofQ (invSucc c)) (norm (F z)) → Eqv (wF1 F F' (E1 + 1) c0 z) (wF1 F F' (E2 + 1) c0 z) := fun z hz =>
    mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (kern0_inv h1 hz) (eqv_symm (kern0_inv h2 hz))))
  rint_congr_bd (ucs_wF1 h (E1 + 1) hM c0 hc).2 (ucs_wF1 h (E2 + 1) hM c0 hc).2 hM hM
    (fun y t hy => by
      rcases hy with rfl | rfl
      · exact pt _ (hlow t).1
      · exact pt _ (hlow t).2.1)
    (fun x t hx => by
      rcases hx with rfl | rfl
      · exact pt _ (hlow t).2.2.1
      · exact pt _ (hlow t).2.2.2)

theorem cancel_left_alg {X W : Cx} (h : Eqv X (X + W)) : Eqv W (ofR (R.ofQ 0)) :=
  eqv_trans (CE.eqv [X, W] (e1 := .var 1) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0)))
      (fun v => by cering) (fun v => by cering))
    (eqv_trans (add_respects (eqv_symm h) (eqv_refl _)) (sub_self_zero X))

theorem add_zero_r1 {X W : Cx} (h : Eqv W (ofR (R.ofQ 0))) : Eqv (X + W) X :=
  eqv_trans (add_respects (eqv_refl _) h) (eqv_symm (add_zero' X))

theorem q_db (L : Nat) (hL : 1 ≤ L) : Q.Le (mq 4 * rho 3 + mq L * invSucc 3) (mq (4 * L)) := by
  unfold Q.Le rho; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; omega

/-- The Taylor discs of index `3` around the points of `r` lie in the big square. -/
theorem db_bigSq {r : Rct} {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) :
    ∀ z, r.In z → ∀ w, DB z 3 w → (bigSq x0 y0 (4 * pw32 0 K - 1)).In w := fun z hz w hw => by
  refine hsub_sq x0 y0 0 K w ?_
  have e : Eqv (w + -ctr x0 y0) ((w + -z) + (z + -ctr x0 y0)) :=
    CE.eqv [w, z, ctr x0 y0] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add hw (hin_lift hin 0 z hz)) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le ?_))
  exact q_db _ (by rw [Lv_succ]; exact pw32_pos 0 K)

/-- **The exact first moment.** If the winding number of `F` around `∂r` equals the number `n` of listed apart zeros, then
  `∮_{∂r} (z − c₀) F'/F dz = 2πi Σ_{i<n} (zᵢ − c₀)`. -/
theorem wind1_exact {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat}
    (c0 : Cx) {Bc : Nat} (hc : R.Le (norm c0) (R.ofQ (mq Bc))) (n : Nat) {F F' : Cx → Cx} (hF : HoloR r F F')
    (hB : HoloR (bigSq x0 y0 (4 * pw32 n K - 1)) F F') (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r F c) (hn : Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv (wind1 hF (2 * (2 * c + 1) + 1 + 1) hM c0 hc) (c2pi * sumZ c0 zs n) := by
  obtain ⟨G, G', hG, hGB, cG, lG, hw, hw1⟩ := wind1_iter2 hM hM1 hin c0 hc n hF hB zs h0s hap hlow
  -- the quotient has winding number `0`
  have hz : Eqv (windI hG (2 * (2 * cG + 1) + 1 + 1) hM) (ofR (R.ofQ 0)) := cancel_left_alg (eqv_trans (eqv_symm hn) hw)
  have hz' : Eqv (windI hG (2 * (2 * (2 * cG + 1) + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq 0))) :=
    eqv_trans (windI_mod hG (c := cG) (by omega) (Nat.le_refl _) hM lG) (eqv_trans hz c2pi_zero)
  -- hence it is bounded below on `r`
  obtain ⟨K', hK'⟩ := wind_zero_low hGB (ctr x0 y0) (Lv 0 K) (hsub_sq x0 y0 0 K) hG (hin_lift hin 0) (Nat.le_refl _)
    hM hM1 lG hz'
  have hlow2 : ∀ z, r.In z → R.Le (R.ofQ (invSucc (K' + cG))) (norm (G z)) := fun z hz =>
    R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (hK' z hz)
  -- and its weighted integral vanishes
  have h0 := wind1_zero hGB (db_bigSq hin) hlow2 hM hM1 hG c0 hc
  have hm := wind1_mod hG (c := cG) (E1 := 2 * (2 * cG + 1) + 1) (E2 := 2 * (2 * (K' + cG) + 1) + 1) (Nat.le_refl _)
    (by omega) hM lG c0 hc
  exact eqv_trans hw1 (add_zero_r1 (eqv_trans hm h0))

end Cx

end TDLean.Constructive
