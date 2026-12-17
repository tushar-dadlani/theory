/-
  TDLean.Constructive.CxShiftGen -- **a generic contour shift between two horizontal lines** (Move 7, stage 2; W822).

  For `F` uniformly continuous on every rectangle `r_N = [−(N+1), N+1] × [y₁, y₂]` (`Cx.sgR`), with
  `∮_{∂r_N} F = V` for every `N`, both horizontal lines integrable (`LocUC`, `TDecay`) and the vertical sides
  `x = ±(N+1)` bounded by `C/(N+1)`:
  **`Cx.shift_gen`**: `∫_ℝ F(u + iy₂) du − ∫_ℝ F(u + iy₁) du = −V`.
  (`∮` is bottom + right − top − left, so top − bottom = right − left − `V`, and the sides vanish as `N → ∞`.)

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLineK4UC
import TDLean.Constructive.CxGaussShift
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The rectangle `[−(N+1), N+1] × [y₁, y₂]`. -/
def sgR (N : Nat) {y1 y2 : Q} (hy : Q.Lt y1 y2) : Rct := ⟨-mq (N + 1), mq (N + 1), y1, y2, negmq_lt_mq N, hy⟩

theorem sgR_bd (N : Nat) {y1 y2 : Q} (hy : Q.Lt y1 y2) {Bb : Nat} (hb1 : Q.Le (Q.abs y1) (mq Bb))
    (hb2 : Q.Le (Q.abs y2) (mq Bb)) : (sgR N hy).Bd (N + 1 + Bb) :=
  ⟨Q.le_trans (negmq_abs_le (N + 1)) (mq_le_of (Nat.le_add_right _ _)),
   Q.le_trans (mq_abs_le (N + 1)) (mq_le_of (Nat.le_add_right _ _)),
   Q.le_trans hb1 (mq_le_of (Nat.le_add_left _ _)), Q.le_trans hb2 (mq_le_of (Nat.le_add_left _ _))⟩

theorem sgs_alg (Lt Lb T B V1 V2 V Rr : Cx) (h : Eqv Rr (B + V1 + -T + -V2)) :
    Eqv ((Lt + -Lb) + -(-V)) ((Lt + -T) + -(Lb + -B) + (V1 + -V2) + (V + -Rr)) := by
  refine eqv_trans ?_ (add_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects (eqv_symm h))))
  exact CE.eqv [Lt, Lb, T, B, V1, V2, V]
    (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.neg (.var 6))))
    (e2 := .add (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 3)))))
      (.add (.var 4) (.neg (.var 5)))) (.add (.var 6) (.neg (.add (.add (.add (.var 3) (.var 4)) (.neg (.var 2)))
        (.neg (.var 5)))))) (fun v => by cering) (fun v => by cering)

theorem qabs_sub_le {a b : Q} {B : Nat} (ha : Q.Le (Q.abs a) (mq B)) (hb : Q.Le (Q.abs b) (mq B)) :
    Q.Le (Q.abs (b - a)) (mq (B + B)) :=
  Q.le_trans (Q.abs_add_le b (-a)) (Q.le_trans (Q.add_le_add hb (Q.le_trans (Q.le_of_eqv (Q.abs_neg a)) ha))
    (Q.le_of_eqv (mq_addQ B B)))

/-- A vertical side is `≤ 4·C·Bb/(N+1)`. -/
theorem vside_gen {F : Cx → Cx} {x y1 y2 : Q} {Bb C N M : Nat} {ω : Nat → Nat}
    (hb1 : Q.Le (Q.abs y1) (mq Bb)) (hb2 : Q.Le (Q.abs y2) (mq Bb))
    (hU : UCI (fun t => F (vp x y1 y2 t) * cI) M ω) (h1 : Q.Le (Q.abs y1) (mq M)) (h2 : Q.Le (Q.abs y2) (mq M))
    (hv : ∀ t, R.Le (norm (F (vp x y1 y2 t))) (R.ofQ (mq C * invSucc N))) :
    R.Le (norm (intI _ hU h1 h2)) (R.ofQ (mq (4 * (C * Bb)) * invSucc N)) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq C * invSucc N)) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  refine R.le_trans (intI_bound_R hU h1 h2 hc fun t _ => R.le_trans (norm_mul_cI _) (hv t)) ?_
  have hd := R.ofQ_le (qabs_sub_le hb1 hb2)
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left' hc hd) (R.mul_le_mul_left' hc hd)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.mul (.const (mq C * invSucc N)) (.const (mq (Bb + Bb))))
      (.mul (.const (mq C * invSucc N)) (.const (mq (Bb + Bb)))))
    (e2 := .const (mq (4 * (C * Bb)) * invSucc N)) fun v => by qrc

/-- **The generic contour shift**: `∫ F(u + iy₂) du − ∫ F(u + iy₁) du = −V`. -/
theorem shift_gen {F : Cx → Cx} (Fe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {y1 y2 : Q} (hy : Q.Lt y1 y2)
    {Bb : Nat} (hb1 : Q.Le (Q.abs y1) (mq Bb)) (hb2 : Q.Le (Q.abs y2) (mq Bb))
    {ωR : Nat → Nat → Nat} (hU : ∀ N, UCS (sgR N hy).In F (ωR N)) {V : Cx}
    (hV : ∀ N, Eqv (rint F (sgR N hy) (hU N) (sgR_bd N hy hb1 hb2)) V)
    {ωT ωB : Nat → Nat → Nat} {KT KB : Nat}
    (hUT : LocUC (fun u => F ⟨u, R.ofQ y2⟩) ωT) (hDT : TDecay (fun u => F ⟨u, R.ofQ y2⟩) KT)
    (hUB : LocUC (fun u => F ⟨u, R.ofQ y1⟩) ωB) (hDB : TDecay (fun u => F ⟨u, R.ofQ y1⟩) KB)
    {C : Nat} (hvR : ∀ N t, R.Le (norm (F (vp (mq (N + 1)) y1 y2 t))) (R.ofQ (mq C * invSucc N)))
    (hvL : ∀ N t, R.Le (norm (F (vp (-mq (N + 1)) y1 y2 t))) (R.ofQ (mq C * invSucc N))) :
    Eqv (LInt (fun u => F ⟨u, R.ofQ y2⟩) hUT hDT + -LInt (fun u => F ⟨u, R.ofQ y1⟩) hUB hDB) (-V) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 4 + 4 + 4 * (C * Bb) + 4 * (C * Bb)) fun k => ?_)
  obtain ⟨N, hN⟩ : ∃ N, N = dμ (2 * KT) 0 k + dμ (2 * KB) 0 k + k := ⟨_, rfl⟩
  have tT := LInt_trunc hUT hDT k N (by omega)
  have tB := LInt_trunc hUB hDB k N (by omega)
  have hM := sgR_bd N hy hb1 hb2
  have cT := intI_congr_on (hp_uci (hU N) (Q.le_of_lt hy) (Q.le_refl y2) (N + 1 + Bb))
    (hUT (N + 1)) hM.x1 hM.x2 (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))
    (Q.le_of_lt (negmq_lt_mq N)) fun q h0 h1 => Fe ⟨clamp_self h0 h1, R.eqv_refl _⟩
  have cB := intI_congr_on (hp_uci (hU N) (Q.le_refl y1) (Q.le_of_lt hy) (N + 1 + Bb))
    (hUB (N + 1)) hM.x1 hM.x2 (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))
    (Q.le_of_lt (negmq_lt_mq N)) fun q h0 h1 => Fe ⟨clamp_self h0 h1, R.eqv_refl _⟩
  have v1 := vside_gen hb1 hb2 (vp_uci (hU N) (Q.le_of_lt (negmq_lt_mq N)) (Q.le_refl _) (N + 1 + Bb)) hM.y1 hM.y2
    (hvR N)
  have v2 := vside_gen hb1 hb2 (vp_uci (hU N) (Q.le_refl _) (Q.le_of_lt (negmq_lt_mq N)) (N + 1 + Bb)) hM.y1 hM.y2
    (hvL N)
  have hkN : Q.Le (mq (4 * (C * Bb)) * invSucc N) (mq (4 * (C * Bb)) * invSucc k) :=
    Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_anti (by omega))
  have e := sgs_alg (LInt (fun u => F ⟨u, R.ofQ y2⟩) hUT hDT) (LInt (fun u => F ⟨u, R.ofQ y1⟩) hUB hDB)
    _ _ _ _ V (rint F (sgR N hy) (hU N) hM) (eqv_refl _)
  have hR0 : R.Le (norm (V + -rint F (sgR N hy) (hU N) hM)) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (eqv_symm (hV N)) (eqv_refl _)) (add_neg _)))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects cT))) tT)
      (R.le_of_eqv_of_le (norm_neg _) (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _)
        (neg_respects cB))) tB))))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans v1 (R.ofQ_le hkN))
        (R.le_of_eqv_of_le (norm_neg _) (R.le_trans v2 (R.ofQ_le hkN)))))))
    hR0) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.add (.const (ofInt ((4 : Nat) : Int) * invSucc k))
      (.const (ofInt ((4 : Nat) : Int) * invSucc k))) (.add (.const (mq (4 * (C * Bb)) * invSucc k))
      (.const (mq (4 * (C * Bb)) * invSucc k)))) (.const 0))
    (e2 := .add (.const 0) (.const (ofInt ((4 + 4 + 4 * (C * Bb) + 4 * (C * Bb) : Nat) : Int) * invSucc k)))
    fun v => by
      simp only [RE.ev]; generalize C * Bb = E; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, Int.natCast_mul, Int.natCast_add]; push_cast; iring

end Cx

end TDLean.Constructive
