/-
  TDLean.Constructive.CxEFBlocks2 -- **W326: EF9b, the explicit-formula integrand on the sides of one box**.

  On the sides of a box between two chosen lines at height `T`, `|G| ≥ 1/(k_T+1)` (`Cx.GT_onBdT`). There the global
  integrand `g·(1/(s−1) − G′/G)` (one clamp square for the whole left rectangle) agrees with the box's own, the clamp
  is inactive, and
  * `Cx.box_hlf_bd`: `‖g·(1/(s−1) − G′/G)‖ ≤ B·2(M+1)·81 + B·(η_B + (2M+1)·η′_B)·2(k_T+1)` on all four sides,
    with `B` a bound for `g`, `M` for the corners, `η_B`, `η′_B` the bounds of `η`, `η′` on the box's own clamp square;
    the constant depends on the box (its height `T` and line constant `c`), not on the whole rectangle;
  * `Cx.stack_hlf_bd`: the same for the `k`-th box of the stack in the left rectangle (`Cx.left_res`).
  Small projection lemmas (`Cx.onBd_left` …) read off one side of a box without unfolding concrete line heights.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFBlocks

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable {X : Nat} {a b : Q} {h : Q.Lt a b} {P : Cx → Prop} (hO : OnBd (boxT X a b h) P) (t : R)
include hO

theorem onBd_bot : P (hp a (invSucc X) σc t) := (hO t).1
theorem onBd_top : P (hp b (invSucc X) σc t) := (hO t).2.1
theorem onBd_left : P (vp (invSucc X) a b t) := (hO t).2.2.1
theorem onBd_right : P (vp σc a b t) := (hO t).2.2.2

end

/-- The constant of `Cx.box_hlf_bd`. -/
abbrev hlfB (B M X T c : Nat) : Nat :=
  B * (2 * (M + 1) * ((8 + 1) * (8 + 1))) +
    B * ((etaB (2 * X + 1) (T + 8) + (2 * M + 1) * etaDB (2 * X + 1) (T + 8)) * (2 * (kgT X T c + 1)))

/-- **The explicit-formula integrand on the sides of one box**, bounded by the box's own constants. -/
theorem box_hlf_bd {X T c W m M B : Nat} {y1 y2 : Q} {hy : Q.Lt y1 y2} (hX1 : 1 ≤ X)
    (hXL : 4 * zXT (T + 3) + 3 ≤ X) (hL1 : HLine y1 c) (hL2 : HLine y2 c) (hZy : Q.Le (mq (2 * 2)) y1)
    (hy1 : Q.Le (mq T + -invSucc 3) y1) (hy2 : Q.Le y2 (mq (T + 2) + invSucc 3))
    (hWp : 1 ≤ W) (hW1 : Q.Le (-mq W + invSucc 1) y1) (hW2 : Q.Le y2 (mq W + -invSucc 1))
    (hm : 2 * kgT X T c + 2 ≤ m) (hM : (boxT X y1 y2 hy).Bd M) {F : Cx → Cx}
    (hF : ∀ z, (boxT X y1 y2 hy).In z → R.Le (norm (F z)) (R.ofQ (mq B))) :
    OnBd (boxT X y1 y2 hy) (fun z => R.Le (norm (F z * kern 1 0 (8 + 1) z + -HZt X W m F z))
      (R.ofQ (mq (hlfB B M X T c)))) := by
  have onb := GT_onBdT (hy := hy) hX1 hXL hL1 hL2 hZy hy1 hy2
  have at_pt : ∀ z, (boxT X y1 y2 hy).In z →
      R.Le (R.ofQ (invSucc (kgT X T c))) (norm (GT mq2_nonneg (boxT_edom X T) z)) →
      R.Le (norm (F z * kern 1 0 (8 + 1) z + -HZt X W m F z)) (R.ofQ (mq (hlfB B M X T c))) := by
    intro z hz hlow
    have hxk := fatT_box (μ := 0) (invSucc_nonneg _) hy1 hy2 (fat_of_near hz (self_near (Q.le_refl 0)))
    have hxg : Box (x0G X W) (mq 0) (mq W) z :=
      fatB0 hWp (μ := 0) (invSucc_nonneg _) hW1 hW2 (fat_of_near hz (self_near (Q.le_refl 0)))
    have e := GT_agree mq2_nonneg (boxT_edom X T) (ofInt_nonneg W) (boxG_edom X W 0) hxk hxg
    have ag := wF_agree e.1 e.2 hlow (Nat.le_refl _) hm
    have hS1 : R.Le (norm (z + -ofR (R.ofQ 1))) (R.ofQ (mq (2 * M + 1))) := bd_add (in_ballR hM hz) norm_mone_le
    have hGD : R.Le (norm (GTD mq2_nonneg (boxT_edom X T) z))
        (R.ofQ (mq (etaB (2 * X + 1) (T + 8) + (2 * M + 1) * etaDB (2 * X + 1) (T + 8)))) :=
      bd_add (eT_bd mq2_nonneg (boxT_edom X T) z) (bd_mul hS1 (eTD_bd mq2_nonneg (boxT_edom X T) z))
    have hW := wF_bd hlow (Nat.le_refl _) hGD
    have hZ : R.Le (norm (HZt X W m F z))
        (R.ofQ (mq (B * ((etaB (2 * X + 1) (T + 8) + (2 * M + 1) * etaDB (2 * X + 1) (T + 8)) *
          (2 * (kgT X T c + 1)))))) :=
      R.le_of_eqv_of_le (norm_respects (mul_respects (eqv_refl _) (eqv_symm ag))) (bd_mul (hF z hz) hW)
    exact bd_add (bd_mul (hF z hz) (kern_bd_box (in_pboxP hM hz q_abs1 q_abs0))) (bd_neg hZ)
  intro t
  exact ⟨at_pt _ (hp_in _ (Q.le_refl _) (Q.le_of_lt hy) t) (onb t).1,
    at_pt _ (hp_in _ (Q.le_of_lt hy) (Q.le_refl _) t) (onb t).2.1,
    at_pt _ (vp_in _ (Q.le_refl _) (Q.le_of_lt (qlt_X X)) t) (onb t).2.2.1,
    at_pt _ (vp_in _ (Q.le_of_lt (qlt_X X)) (Q.le_refl _) t) (onb t).2.2.2⟩

theorem five_ge (k : Nat) : 2 * 1 + 3 ≤ 5 + 2 * k := by omega
theorem two_succ (k : Nat) : 5 + 2 * (k + 1) = 5 + 2 * k + 2 := by omega
theorem negW_lo (W k : Nat) : Q.Le (-mq W + invSucc 1) (mq (5 + 2 * k) + -invSucc 3) := by qfx

/-- The `k`-th box of the stack lies in the left rectangle. -/
theorem box_in_left {K k : Nat} {f : Nat → Nat} (hk : k ≤ K) {z : Cx}
    (hz : (boxT (XS 5 K) (yS 5 f k) (yS 5 f (k + 1)) (yS_lt 5 f k)).In z) : (rleft K f).In z :=
  boxT_mono (X := XS 5 K) (h := yS_lt 5 f k) (h' := yS5_top K f)
    (Q.le_trans (Q.le_of_lt (Q.lt_trans (q_neg_lt (rtall_lt (yS_lt 5 f) K)) (qneg_lt_self (yS5_lo f))))
      (y_mono (yS_lt 5 f) k (Nat.zero_le k)))
    (y_mono (yS_lt 5 f) (K + 1) (Nat.succ_le_succ hk)) hz

/-- **The explicit-formula integrand on the sides of the `k`-th box of the stack.** -/
theorem stack_hlf_bd (N K : Nat) {f : Nat → Nat} (hL : ∀ k, k ≤ K + 1 → HLine (yS 5 f k) (clT (5 + 2 * k)))
    {W m : Nat} (hW : 5 + 2 * K + 3 ≤ W) (hm : 2 * kgS 5 K + 2 ≤ m) {k : Nat} (hk : k ≤ K) :
    OnBd (boxT (XS 5 K) (yS 5 f k) (yS 5 f (k + 1)) (yS_lt 5 f k)) (fun z => R.Le (norm (HLf N (XS 5 K) W m z))
      (R.ofQ (mq (hlfB (gmH K f N).B (MK K) (XS 5 K) (5 + 2 * k) (cSt 5 k))))) := by
  have hL1 : HLine (yS 5 f k) (cSt 5 k) := HLine.mono (y := yS 5 f k) (c := clT (5 + 2 * k)) (c' := cSt 5 k)
    (hL k (Nat.le_succ_of_le hk)) (Nat.le_add_right (clT (5 + 2 * k)) (clT (5 + 2 * (k + 1))))
  have hL2 : HLine (yS 5 f (k + 1)) (cSt 5 k) := HLine.mono (y := yS 5 f (k + 1))
    (c := clT (5 + 2 * (k + 1))) (c' := cSt 5 k) (hL (k + 1) (Nat.succ_le_succ hk))
    (Nat.le_add_left (clT (5 + 2 * (k + 1))) (clT (5 + 2 * k)))
  have hy1 : Q.Le (mq (5 + 2 * k) + -invSucc 3) (yS 5 f k) := yS_lo 5 f k
  have hy2 : Q.Le (yS 5 f (k + 1)) (mq (5 + 2 * k + 2) + invSucc 3) := by
    have h := yS_hi 5 f (k + 1)
    rw [two_succ k] at h
    exact h
  have hkg : 2 * kgT (XS 5 K) (5 + 2 * k) (cSt 5 k) + 2 ≤ m :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (le_natSumK (fun k => kgT (XS 5 K) (5 + 2 * k) (cSt 5 k)) K hk)) 2) hm
  exact box_hlf_bd (x1_le1 K) (le_natSumK (fun k => 4 * zXT (5 + 2 * k + 3) + 3) K hk) hL1 hL2
    (Q.le_trans (yZ_q (five_ge k)) hy1) hy1 hy2 (one_le_W hW) (Q.le_trans (negW_lo W k) hy1)
    (Q.le_trans (y_mono (yS_lt 5 f) (K + 1) (Nat.succ_le_succ hk)) (Q.le_trans (yS_hi 5 f (K + 1)) (top_le_W hW)))
    hkg (boxT_bd (mk_x1 _ K) (mk_x2 K) (yS_abs K f (Nat.le_succ_of_le hk)) (yS_abs K f (Nat.succ_le_succ hk)))
    (fun z hz => (gmH K f N).bF z (sub_big z (box_in_left hk hz)))

end Cx

end TDLean.Constructive
