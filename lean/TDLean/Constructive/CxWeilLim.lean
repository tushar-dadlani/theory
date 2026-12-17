/-
  TDLean.Constructive.CxWeilLim -- **W869: the Weil contour integral at good heights converges to the arithmetic side**
  (move 7, stage 3, items 5–6).

  `Cx.WSide k K`: a height `y ∈ [k+1, k+2)` (w-coordinates, `Im w = ±y`, i.e. `Im s = ±2y`) with, on the
  bottom side `−1/4 ≤ Re w ≤ 3/4`, `Im w = −y`, a lower bound `|ξ| ≥ 1/(c + 1)` and the bound
  `‖ξ′/ξ‖ ≤ K (k+1)²` (any fixed polynomial growth below `T⁴` would do; the classical bound is `O(log² T)`).

  On the symmetric rectangles `rWk G = [−1/4, 3/4] × [−y k, y k]`, with kernel index `mWk G` (above the thresholds
  of `Cx.xiE_low` on the right edge and of `c k` on the bottom side), `windW G = ∮ tfW·ξ′·kern(ξ)`:

  * `Cx.tfW_hz4`: `|tfW(x + iy)| ≤ CW/(N+1)⁴` for `−1/4 ≤ x ≤ 3/4`, `|y| ≥ N + 1`;
  * `Cx.botW_bd`: the bottom side is `≤ 2·CW·K/(k+1)²`;
  * `Cx.rightW_k`: the right edge is `i·∫_{−y}^{y} edgeF` (`Cx.wFh_split`, `Cx.xiE_low`);
  * `Cx.edge_trunc`: `∫_{−y}^{y} edgeF → ∫_ℝ edgeF` for `y ∈ [k+1, k+2)`;
  * **`Cx.windW_lim`**: for every `n` and every `k ≥ kW n`:
    `‖windW G − 2i·WArith‖ ≤ (8 + 8K_F + 4·CW·K)/(n+1)`, `K_F = edgeF_dec.1`;
    i.e. **`(1/2πi)∮_{∂R_{y_k}} tfW ξ′/ξ dw → WArith/π`**, `WArith = wPole + wLogPi + wPsi − 2Σ_{m≤6} wPrimeT m`.

  The hypotheses on the bottom side are the content of "good heights" (item 5); they are carried as data in `WSide`.
  `Cx.windW_lim_ex`: the same with the heights only known to exist (`∀ k ≥ 1, Nonempty (WSide k K)`).

  Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilArith
import TDLean.Constructive.CxHardyComb
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem tfW_hz4 {z : Cx} {N : Nat} (h1 : R.Le (R.ofQ (-invSucc 3)) z.re) (h2 : R.Le z.re (R.ofQ (invSucc 3 + invSucc 1)))
    (hy : R.Le (R.ofQ (mq (N + 1))) (R.abs z.im)) : R.Le (norm (tfW z)) (R.ofQ (mq CW * (invSucc N * invSucc N * (invSucc N * invSucc N)))) := by
  have e : Eqv (wC * z + wD) ⟨R.ofQ (mq 2) * z.im, R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)⟩ :=
    ⟨RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const (-mq 2)) (.var 1)))) (.const 0))
        (e2 := .mul (.const (mq 2)) (.var 1)) fun v => by qrc,
      RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.var 1)) (.mul (.const (-mq 2)) (.var 0))) (.const (invSucc 1)))
        (e2 := .add (.const (invSucc 1)) (.neg (.mul (.const (mq 2)) (.var 0)))) fun v => by qrc⟩
  have hT : Eqv (tfW z) (tfH ⟨R.ofQ (mq 2) * z.im, R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)⟩) := tfHEnt.eF e
  refine R.le_trans (R.le_of_eqv (norm_respects hT)) ?_
  generalize hu : (⟨R.ofQ (mq 2) * z.im, R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)⟩ : Cx) = u
  have hure : R.Eqv u.re (R.ofQ (mq 2) * z.im) := by rw [← hu]; exact R.eqv_refl _
  have huim : R.Eqv u.im (R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)) := by rw [← hu]; exact R.eqv_refl _
  have hd := tfH_decay u
  -- `|Im u| ≤ 1`
  have hm2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg 2)
  have a1 : R.Le u.im (R.ofQ (mq 1)) := by
    refine R.le_trans (R.le_of_eqv huim) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg
      (R.mul_le_mul_left' hm2 h1))) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.mul (.const (mq 2)) (.const (-invSucc 3)))))
      (e2 := .const (mq 1)) fun v => by simp only [RE.ev]; decide
  have a2 : R.Le (-u.im) (R.ofQ (mq 1)) := by
    refine R.le_trans (R.le_of_eqv (R.neg_respects huim)) (R.le_trans (R.le_of_eqv (RE.eqv [z.re]
      (e1 := .neg (.add (.const (invSucc 1)) (.neg (.mul (.const (mq 2)) (.var 0)))))
      (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.const (invSucc 1)))) fun v => by qrc))
      (R.le_trans (R.add_le_add (R.mul_le_mul_left' hm2 h2) (R.le_refl _)) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.mul (.const (mq 2)) (.const (invSucc 3 + invSucc 1))) (.neg (.const (invSucc 1))))
      (e2 := .const (mq 1)) fun v => by simp only [RE.ev]; decide
  have him := R.abs_le_of_both a1 a2
  have hE : R.Le (R.ofQ (mq (tfC * tfC)) * R.exp (R.abs u.im + R.abs u.im)) (R.ofQ (mq CW)) := by
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.exp_mono (R.le_trans
      (R.add_le_add him him) (R.le_of_eqv (mq_addR 1 1)))) e2_le8)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (mq (tfC * tfC))) (.const (mq 8))) (e2 := .const (mq CW)) fun v => by
      simp only [RE.ev]; unfold CW; generalize tfC = c; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den,
        Int.natCast_mul]; push_cast; iring
  -- `N + 1 ≤ 1 + (Re u)²`
  have hab : R.Le (R.ofQ (mq (N + 1))) (R.abs u.re) := by
    refine R.le_trans hy (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.abs z.im] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.abs_nonneg z.im)))
      (R.le_of_eqv ?_))
    refine R.eqv_trans ?_ (R.eqv_symm (R.eqv_trans (R.abs_respects hure) (R.abs_mul_eqv _ _)))
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_symm (R.eqv_trans (RE.eqv [] (e1 := .abs (.const (mq 2)))
      (e2 := .const (Q.abs (mq 2))) fun _ => Q.eqv_refl _) (R.ofQ_eqv (show Q.Eqv (Q.abs (mq 2)) (mq 2) by decide))))
      (R.eqv_refl _))
    exact RE.eqv [R.abs z.im] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc
  have hsq := sq_ge (ofInt_nonneg _) hab
  have hY : R.Le (R.ofQ (mq (N + 1) * mq (N + 1))) (R.ofQ 1 + u.re * u.re) :=
    R.le_trans hsq (R.le_trans (R.le_of_eqv (RE.eqv [u.re * u.re]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _)
      (R.ofQ_le (by decide : Q.Le 0 1))) (R.le_of_eqv (RE.eqv [u.re * u.re] (e1 := .add (.var 0) (.const 1))
      (e2 := .add (.const 1) (.var 0)) fun v => by qrc))))
  generalize R.ofQ 1 + u.re * u.re = Y at hd hY
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (mq (N + 1) * mq (N + 1))) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))
  have hYY : R.Le (R.ofQ (mq (N + 1) * mq (N + 1)) * R.ofQ (mq (N + 1) * mq (N + 1))) (Y * Y) :=
    rmul_le2 hY hY (R.le_trans hq0 hY) hq0
  have hN := norm_nonneg (tfH u)
  have h3 : R.Le (norm (tfH u) * (R.ofQ (mq (N + 1) * mq (N + 1)) * R.ofQ (mq (N + 1) * mq (N + 1)))) (R.ofQ (mq CW)) :=
    R.le_trans (R.mul_le_mul_left' hN hYY) (R.le_trans hd hE)
  generalize norm (tfH u) = X at h3 hN
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.mul (.var 0) (.mul (.const (mq (N + 1) * mq (N + 1))) (.const (mq (N + 1) * mq (N + 1)))))
      (.const (invSucc N * invSucc N * (invSucc N * invSucc N)))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_nonneg h3 (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
      (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq CW)) (.const (invSucc N * invSucc N * (invSucc N * invSucc N))))
    (e2 := .const (mq CW * (invSucc N * invSucc N * (invSucc N * invSucc N)))) fun v => by qrc

/-! ## Good heights -/

/-- **A good height for the Weil contour** in `[k+1, k+2)` (w-coordinates), with `‖ξ′/ξ‖ ≤ Kg (k+1)²` on the
  bottom side. -/
structure WSide (k Kg : Nat) where
  y : Q
  c : Nat
  ylo : Q.Le (mq (k + 1)) y
  yhi : Q.Lt y (mq (k + 2))
  low : ∀ (x : R), R.Le (R.ofQ (-invSucc 3)) x → R.Le x (R.ofQ (invSucc 3 + invSucc 1)) →
    R.Le (R.ofQ (invSucc c)) (norm (Xi ⟨x, R.ofQ (-y)⟩))
  ld : ∀ (x : R), R.Le (R.ofQ (-invSucc 3)) x → R.Le x (R.ofQ (invSucc 3 + invSucc 1)) →
    ∀ a : Apart0 (Xi ⟨x, R.ofQ (-y)⟩),
      R.Le (norm (Xid ⟨x, R.ofQ (-y)⟩ * inv _ a)) (R.ofQ (mq (Kg * (k + 1) * (k + 1))))

theorem ylt_k {k Kg : Nat} (G : WSide k Kg) : Q.Lt (-G.y) (G.y) :=
  Q.lt_of_le_of_lt (Q.neg_le_neg' (G.ylo)) (Q.lt_of_lt_of_le (negmq_lt_mq k) (G.ylo))

/-- The symmetric rectangle `[−1/4, 3/4] × [−y k, y k]`. -/
def rWk {k Kg : Nat} (G : WSide k Kg) : Rct := ⟨-invSucc 3, invSucc 3 + invSucc 1, -G.y, G.y, by decide, ylt_k G⟩

theorem wqabs_y {k Kg : Nat} (G : WSide k Kg) : Q.Le (Q.abs (G.y)) (mq (k + 2)) :=
  Q.abs_le_between (negmq_abs_le (k + 2)) (mq_abs_le (k + 2))
    (Q.le_trans (Q.neg_le_neg' (mq_le_of (Nat.le_succ (k + 1)))) (Q.le_trans (Q.le_of_lt (negmq_lt_mq k)) (G.ylo)))
    (Q.le_of_lt (G.yhi))

theorem wqabs_ny {k Kg : Nat} (G : WSide k Kg) : Q.Le (Q.abs (-G.y)) (mq (k + 2)) :=
  Q.le_trans (Q.le_of_eqv (Q.abs_neg _)) (wqabs_y G)

theorem rWk_bd {k Kg : Nat} (G : WSide k Kg) : (rWk G).Bd (k + 2) :=
  ⟨Q.le_trans (by decide : Q.Le (Q.abs (-invSucc 3)) (mq 1)) (mq_le_of (Nat.le_add_left _ _)),
   Q.le_trans (by decide : Q.Le (Q.abs (invSucc 3 + invSucc 1)) (mq 1)) (mq_le_of (Nat.le_add_left _ _)),
   wqabs_ny G, wqabs_y G⟩

/-- The lower-bound index on `∂(rWk G)` (right edge and bottom side). -/
abbrev cWk {k Kg : Nat} (G : WSide k Kg) : Nat := cXE (k + 2) + G.c

/-- The kernel index. -/
abbrev mWk {k Kg : Nat} (G : WSide k Kg) : Nat := 2 * (2 * cWk G + 1) + 1 + 1

/-- **The Weil contour integral** `∮_{∂(rWk G)} tfW·ξ′·kern(ξ)`. -/
abbrev windW {k Kg : Nat} (G : WSide k Kg) : Cx :=
  windh (tfWEnt.holo (rWk_bd G)) (xiHolo (rWk_bd G)) (mWk G) (rWk_bd G)

theorem wq_neg_lt {a b : Q} (h : Q.Lt a b) : Q.Lt (-b) (-a) := by
  unfold Q.Lt at h ⊢; simp only [neg_num, neg_den]; rw [Int.neg_mul, Int.neg_mul]; exact Int.neg_lt_neg h

theorem wys (y : Q) : Q.Eqv (0 - y) (-y) := by
  unfold Q.Eqv; simp only [Q.sub_def', add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; iring

theorem wys' (y : Q) : Q.Eqv (0 - -y) y := by
  unfold Q.Eqv; simp only [Q.sub_def', add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; iring

theorem wFh_resp (m : Nat) {a b : Cx} (e : Eqv a b) : Eqv (wFh tfW Xi Xid m a) (wFh tfW Xi Xid m b) :=
  mul_respects (tfWEnt.eF e) (mul_respects (Xid_respects e) (kern_respects 0 0 m (Xi_respects e)))

/-! ## The bottom side -/

theorem botW_pt {k Kg : Nat} (G : WSide k Kg) (t : R) :
    R.Le (norm (wFh tfW Xi Xid (mWk G) (hp (rWk G).y1 (rWk G).x1 (rWk G).x2 t)))
      (R.ofQ (mq (CW * Kg) * (invSucc k * invSucc k))) := by
  have hre1 : R.Le (R.ofQ (-invSucc 3)) (R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t) := R.clampQ_lo _ _ _
  have hre2 : R.Le (R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t) (R.ofQ (invSucc 3 + invSucc 1)) :=
    R.clampQ_hi (by decide) _
  have him : R.Le (R.ofQ (mq (k + 1))) (R.abs (R.ofQ (-G.y))) :=
    R.le_trans (R.ofQ_le (G.ylo)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (G.y))
      (e2 := .neg (.const (-G.y))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring))
      (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))))
  have hW := tfW_hz4 (z := ⟨R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t, R.ofQ (-G.y)⟩) hre1 hre2 him
  have hl := G.low _ hre1 hre2
  have hc : R.Le (R.ofQ (invSucc (cWk G))) (norm (Xi ⟨R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t, R.ofQ (-G.y)⟩)) :=
    R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) hl
  have hk := kern0_inv (Nat.le_refl (2 * (2 * cWk G + 1) + 1)) hc
  have hd := G.ld _ hre1 hre2 ⟨cWk G, hc⟩
  show R.Le (norm (tfW ⟨R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t, R.ofQ (-G.y)⟩ *
    (Xid ⟨R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t, R.ofQ (-G.y)⟩ *
      kern 0 0 (2 * (2 * cWk G + 1) + 1 + 1) (Xi ⟨R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t, R.ofQ (-G.y)⟩)))) _
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hW (R.le_of_eqv_of_le (norm_respects
    (mul_respects (eqv_refl _) hk)) hd) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (Q.mul_nonneg
      (invSucc_nonneg _) (invSucc_nonneg _)) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))) (norm_nonneg _))
    (R.le_of_eqv ?_))
  generalize CW = c
  generalize Kg = K
  exact RE.eqv [] (e1 := .mul (.const (mq c * (invSucc k * invSucc k * (invSucc k * invSucc k)))) (.const (mq (K * (k + 1) * (k + 1)))))
    (e2 := .const (mq (c * K) * (invSucc k * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem len1W (C : R) : R.Eqv (C * R.ofQ (Q.abs (invSucc 3 + invSucc 1 - -invSucc 3)) +
    C * R.ofQ (Q.abs (invSucc 3 + invSucc 1 - -invSucc 3))) (C + C) :=
  R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (show Q.Eqv (Q.abs (invSucc 3 + invSucc 1 -
    -invSucc 3)) 1 by decide))) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (show Q.Eqv (Q.abs (invSucc 3 + invSucc 1 -
    -invSucc 3)) 1 by decide)))) (RE.eqv [C] (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.var 0) (.const 1)))
      (e2 := .add (.var 0) (.var 0)) fun v => by qrc)

theorem two_cq (c k : Nat) : R.Eqv (R.ofQ (mq c * (invSucc k * invSucc k)) + R.ofQ (mq c * (invSucc k * invSucc k)))
    (R.ofQ (mq (2 * c) * (invSucc k * invSucc k))) :=
  RE.eqv [] (e1 := .add (.const (mq c * (invSucc k * invSucc k))) (.const (mq c * (invSucc k * invSucc k))))
    (e2 := .const (mq (2 * c) * (invSucc k * invSucc k))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem botW_bd {k Kg : Nat} (G : WSide k Kg) :
    R.Le (norm (intI (fun t => wFh tfW Xi Xid (mWk G) (hp (rWk G).y1 (rWk G).x1 (rWk G).x2 t))
        (hp_uci (ucs_wFh (tfWEnt.holo (rWk_bd G)) (xiHolo (rWk_bd G)) (mWk G)).2 (Q.le_refl _)
          (Q.le_of_lt (rWk G).hy) (k + 2)) (rWk_bd G).x1 (rWk_bd G).x2))
      (R.ofQ (mq (2 * (CW * Kg)) * (invSucc k * invSucc k))) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq (CW * Kg) * (invSucc k * invSucc k))) :=
    R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  have hb := intI_bound_R (hp_uci (ucs_wFh (tfWEnt.holo (rWk_bd G)) (xiHolo (rWk_bd G)) (mWk G)).2 (Q.le_refl _)
          (Q.le_of_lt (rWk G).hy) (k + 2)) (rWk_bd G).x1 (rWk_bd G).x2 hc (fun y _ => botW_pt G y)
  exact R.le_trans hb (R.le_of_eqv (R.eqv_trans (len1W _) (two_cq _ _)))

/-! ## The right edge -/

theorem rightW_k {k Kg : Nat} (G : WSide k Kg) :
    Eqv (intI (fun t => wFh tfW Xi Xid (mWk G) (vp (rWk G).x2 (rWk G).y1 (rWk G).y2 t) * cI)
        (vp_uci (ucs_wFh (tfWEnt.holo (rWk_bd G)) (xiHolo (rWk_bd G)) (mWk G)).2 (Q.le_of_lt (rWk G).hx)
          (Q.le_refl _) (k + 2)) (rWk_bd G).y1 (rWk_bd G).y2)
      (cI * intI edgeF (edgeF_loc.2 (k + 2)) (wqabs_ny G) (wqabs_y G)) := by
  have U := locuc_cmul cI edgeF_loc.2
  refine eqv_trans (intI_congr_on _ (U (k + 2)) (rWk_bd G).y1 (rWk_bd G).y2 (wqabs_ny G) (wqabs_y G)
    (Q.le_of_lt (ylt_k G)) fun q h0 h1 => ?_) (intI_cmul cI (edgeF_loc.2 (k + 2)) (U (k + 2)) _ _)
  have ev : Eqv (vp (rWk G).x2 (rWk G).y1 (rWk G).y2 (R.ofQ q)) (rE (R.ofQ q)) := ⟨R.eqv_refl _, clamp_self h0 h1⟩
  have hq : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq (k + 2))) := R.abs_ofQ_le (Q.abs_le_between (wqabs_ny G) (wqabs_y G) h0 h1)
  have hX : R.Le (R.ofQ (invSucc (cWk G))) (norm (Xi (rE (R.ofQ q)))) :=
    R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (xiE_low hq)
  exact eqv_trans (mul_respects (eqv_trans (wFh_resp _ ev) (wFh_split (Nat.le_refl _) _ hX)) (eqv_refl _)) (mul_comm _ _)

/-! ## Truncation at the good heights -/

theorem tail_piece {f : R → Cx} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC f ω) (hD : TDecay f K) {a b : Q} {k : Nat}
    (ha : Q.Le (Q.abs a) (mq (k + 2))) (hb : Q.Le (Q.abs b) (mq (k + 2))) (hab : Q.Le a b)
    (hfar : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le (R.ofQ (mq (k + 1))) (R.abs y)) :
    R.Le (norm (intI f (hU (k + 2)) ha hb)) (R.ofQ (mq (4 * K) * invSucc (k + 1))) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq K * (invSucc (k + 1) * invSucc (k + 1)))) :=
    R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  have hB := intI_bound_on (hU (k + 2)) ha hb hab hc fun y h0 h1 => R.le_trans (hD (k + 1) y (hfar y h0 h1))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (r2_eqv (k + 1)))
      (RE.eqv [] (e1 := .mul (.const (mq K)) (.const (invSucc (k + 1) * invSucc (k + 1))))
        (e2 := .const (mq K * (invSucc (k + 1) * invSucc (k + 1)))) fun v => by simp only [RE.ev]; exact Q.eqv_refl _)))
  have hl := R.ofQ_le (qabs_sub_le ha hb)
  refine R.le_trans hB (R.le_trans (R.add_le_add (R.mul_le_mul_left' hc hl) (R.mul_le_mul_left' hc hl)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq K * (invSucc (k + 1) * invSucc (k + 1)))) (.const (mq (k + 2 + (k + 2)))))
      (.mul (.const (mq K * (invSucc (k + 1) * invSucc (k + 1)))) (.const (mq (k + 2 + (k + 2))))))
    (e2 := .const (mq (4 * K) * invSucc (k + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem et_alg (L A P1 Iy P2 : Cx) (h : Eqv A (P1 + (Iy + P2))) : Eqv (L + -Iy) ((L + -A) + P1 + P2) := by
  refine eqv_trans ?_ (add_respects (add_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm h))) (eqv_refl _))
    (eqv_refl _))
  exact CE.eqv [L, P1, Iy, P2] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.add (.add (.var 0) (.neg (.add (.var 1) (.add (.var 2) (.var 3))))) (.var 1)) (.var 3))
    (fun v => by cering) (fun v => by cering)

/-- **Truncation at a good height**: `‖∫_ℝ f − ∫_{−y_k}^{y_k} f‖ ≤ (4 + 8K)/(n+1)` for `k ≥ dμ(2K, 0, n) + n`. -/
theorem edge_trunc {f : R → Cx} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC f ω) (hD : TDecay f K) {k Kg : Nat} (G : WSide k Kg)
    {n : Nat} (hk : dμ (2 * K) 0 n + n ≤ k) :
    R.Le (norm (LInt f hU hD + -intI f (hU (k + 2)) (wqabs_ny G) (wqabs_y G))) (R.ofQ (mq (4 + 8 * K) * invSucc n)) := by
  have hfe : ∀ x y : R, R.Eqv x y → Eqv (f x) (f y) := fun _ _ h => locuc_respects hU h
  have t := LInt_trunc hU hD n (k + 1) (by omega)
  have h1 : Q.Lt (-mq (k + 2)) (-G.y) := wq_neg_lt (G.yhi)
  have h2 := ylt_k G
  have h3 := G.yhi
  have s1 := intI_split (hU (k + 2)) hfe (negmq_abs_le (k + 2)) (wqabs_ny G) (mq_abs_le (k + 2)) h1 (Q.lt_trans h2 h3)
  have s2 := intI_split (hU (k + 2)) hfe (wqabs_ny G) (wqabs_y G) (mq_abs_le (k + 2)) h2 h3
  have p1 := tail_piece hU hD (negmq_abs_le (k + 2)) (wqabs_ny G) (Q.le_of_lt h1) fun y _ hy =>
    R.le_trans (R.ofQ_le (G.ylo)) (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (G.y))
      (e2 := .neg (.const (-G.y))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring))
      (R.neg_le_neg hy)) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv y))))
  have p2 := tail_piece hU hD (wqabs_y G) (mq_abs_le (k + 2)) (Q.le_of_lt h3) fun y hy _ =>
    R.le_trans (R.ofQ_le (G.ylo)) (R.le_trans hy (R.le_abs_self' y))
  refine R.le_of_eqv_of_le (norm_respects (et_alg _ _ _ _ _ (eqv_trans s1 (add_respects (eqv_refl _) s2))))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add t p1)) p2) ?_))
  have hq : Q.Le (invSucc (k + 1)) (invSucc n) := invSucc_anti (by omega)
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _) hq)))
    (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _) hq))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.const (ofInt ((4 : Nat) : Int) * invSucc n)) (.const (mq (4 * K) * invSucc n)))
      (.const (mq (4 * K) * invSucc n)))
    (e2 := .const (mq (4 + 8 * K) * invSucc n)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-! ## The limit -/

theorem wl_alg (B I W c : Cx) :
    Eqv ((B + c * I) + (B + c * I) + -(c * W + c * W)) ((I + -W) * c + (I + -W) * c + (B + B)) :=
  CE.eqv [B, I, W, c] (e1 := .add (.add (.add (.var 0) (.mul (.var 3) (.var 1))) (.add (.var 0) (.mul (.var 3) (.var 1))))
      (.neg (.add (.mul (.var 3) (.var 2)) (.mul (.var 3) (.var 2)))))
    (e2 := .add (.add (.mul (.add (.var 1) (.neg (.var 2))) (.var 3)) (.mul (.add (.var 1) (.neg (.var 2))) (.var 3)))
      (.add (.var 0) (.var 0))) (fun v => by cering) (fun v => by cering)

theorem iw_alg (I L : Cx) : Eqv (I + -L) (-(L + -I)) :=
  CE.eqv [I, L] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0))))
    (fun v => by cering) (fun v => by cering)

theorem wl_const (KF c n : Nat) :
    R.Eqv (R.ofQ (mq (4 + 8 * KF) * invSucc n) + R.ofQ (mq (4 + 8 * KF) * invSucc n) +
      (R.ofQ (mq (2 * c) * invSucc n) + R.ofQ (mq (2 * c) * invSucc n))) (R.ofQ (mq (8 + 16 * KF + 4 * c) * invSucc n)) :=
  RE.eqv [] (e1 := .add (.add (.const (mq (4 + 8 * KF) * invSucc n)) (.const (mq (4 + 8 * KF) * invSucc n)))
      (.add (.const (mq (2 * c) * invSucc n)) (.const (mq (2 * c) * invSucc n))))
    (e2 := .const (mq (8 + 16 * KF + 4 * c) * invSucc n)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- The threshold height index for precision `n`. -/
abbrev kW (n : Nat) : Nat := dμ (2 * edgeF_dec.1) 0 n + n

/-- **The Weil contour integral at good heights converges to the arithmetic side**: for `k ≥ kW n`,
  `‖∮_{∂(rWk G)} tfW ξ′/ξ − 2i·WArith‖ ≤ (8 + 16 K_F + 4·CW·K)/(n+1)`. -/
theorem windW_lim {k Kg : Nat} (G : WSide k Kg) {n : Nat} (hk : kW n ≤ k) :
    R.Le (norm (windW G + -(cI * WArith + cI * WArith)))
      (R.ofQ (mq (8 + 16 * edgeF_dec.1 + 4 * (CW * Kg)) * invSucc n)) := by
  have sym := windh_sym (r := rWk G) (show Q.Eqv (hfQ - (invSucc 3 + invSucc 1)) (-invSucc 3) by decide)
    (show Q.Eqv (hfQ - -invSucc 3) (invSucc 3 + invSucc 1) by decide) (wys (G.y)) (wys' (G.y)) (rWk_bd G) (mWk G)
  have e := eqv_trans sym (add_respects (add_respects (eqv_refl _) (rightW_k G)) (add_respects (eqv_refl _) (rightW_k G)))
  have tr := edge_trunc edgeF_loc.2 edgeF_dec.2 G hk
  have hIW : R.Le (norm (intI edgeF (edgeF_loc.2 (k + 2)) (wqabs_ny G) (wqabs_y G) + -WArith))
      (R.ofQ (mq (4 + 8 * edgeF_dec.1) * invSucc n)) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm edgeF_int)))
      (iw_alg _ _))) (R.le_of_eqv_of_le (norm_neg _) tr)
  have hB := botW_bd G
  have hkn : Q.Le (invSucc k * invSucc k) (invSucc n) :=
    Q.le_trans (Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg k) (invSucc_le_one k))
      (Q.le_of_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; iring))) (invSucc_anti (by unfold kW at hk; omega))
  have hB' := R.le_trans hB (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg (2 * (CW * Kg))) hkn))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects e (eqv_refl _)) (wl_alg _ _ _ _)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_mul_cI _) hIW) (R.le_trans (norm_mul_cI _) hIW))) (R.le_trans (norm_add_le _ _)
      (R.add_le_add hB' hB'))) (R.le_of_eqv (wl_const _ _ _))))

/-- **The limit with heights known to exist**: if every unit interval `[k+1, k+2)`, `k ≥ 1`, contains a good height (as a
  proposition), then for `k ≥ kW n` some symmetric rectangle `R_y`, `y ∈ [k+1, k+2)`, has
  `‖∮_{∂R_y} tfW ξ′/ξ − 2i·WArith‖ ≤ (8 + 16K_F + 4·CW·K)/(n+1)`. -/
theorem kW_pos (n : Nat) : 1 ≤ kW n :=
  Nat.le_trans (Nat.pow_pos (Nat.succ_pos _)) (Nat.le_add_right _ _)

theorem windW_lim_ex {Kg : Nat} (hG : ∀ k, 1 ≤ k → Nonempty (WSide k Kg)) {n k : Nat} (hk : kW n ≤ k) :
    ∃ G : WSide k Kg, R.Le (norm (windW G + -(cI * WArith + cI * WArith)))
      (R.ofQ (mq (8 + 16 * edgeF_dec.1 + 4 * (CW * Kg)) * invSucc n)) :=
  match hG k (Nat.le_trans (kW_pos n) hk) with
  | ⟨G⟩ => ⟨G, windW_lim G hk⟩

end Cx

end TDLean.Constructive
