/-
  TDLean.Constructive.CxGWLim -- **W922: the Weil explicit formula for every admissible weight**
  (move 10, family certificates; the W869–W873 chain made generic in the weight).

  For an admissible weight `A` (`Cx.AdmW`, W909) with `adW A w = A.H(−2i w + i/2)` (W911) and the arithmetic side
  `gWArith A = gwPole A + gwLogPi A + gwPsi A − 2·gwLam A` (W913):

  * `Cx.gW_hz4`: `|adW A (x + iy)| ≤ A.CH/(N+1)⁴` for `−1/4 ≤ x ≤ 3/4`, `|y| ≥ N + 1`;
  * `Cx.gwindW A G`: the contour integral `∮_{∂(rWk G)} adW A·ξ′·kern(ξ)` at a good height `G : WSide k Kg` (W869);
  * **`Cx.gwindW_lim`**: for `k ≥ gkW A n`, `‖gwindW A G − 2i·gWArith A‖ ≤ (8 + 16K_F + 4·A.CH·Kg)/(n+1)`;
  * **`Cx.gzerosW_pi`**: over certified zero lists, `‖π·Σ_{i<n} adW A (zᵢ) − gWArith A‖ ≤ (same)/(n′+1)`
    (the zero side: `adW A (1/4 + iγ/2) = A.H(γ)`, `Cx.adW_line`);
  * **`Cx.gweil_explicit A`**: unconditionally, one constant `K` serves every precision `n` and every `k ≥ gkW A n`
    (good heights from `Cx.zside_exists`, W873).

  Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGWTerms
import TDLean.Constructive.CxWeilLandau
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem gW_hz4 (A : AdmW) {z : Cx} {N : Nat} (h1 : R.Le (R.ofQ (-invSucc 3)) z.re) (h2 : R.Le z.re (R.ofQ (invSucc 3 + invSucc 1)))
    (hy : R.Le (R.ofQ (mq (N + 1))) (R.abs z.im)) : R.Le (norm ((adW A) z)) (R.ofQ (mq A.CH * (invSucc N * invSucc N * (invSucc N * invSucc N)))) := by
  have e : Eqv (wC * z + wD) ⟨R.ofQ (mq 2) * z.im, R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)⟩ :=
    ⟨RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const (-mq 2)) (.var 1)))) (.const 0))
        (e2 := .mul (.const (mq 2)) (.var 1)) fun v => by qrc,
      RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.var 1)) (.mul (.const (-mq 2)) (.var 0))) (.const (invSucc 1)))
        (e2 := .add (.const (invSucc 1)) (.neg (.mul (.const (mq 2)) (.var 0)))) fun v => by qrc⟩
  have hT : Eqv ((adW A) z) (A.H ⟨R.ofQ (mq 2) * z.im, R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)⟩) := A.ent.eF e
  refine R.le_trans (R.le_of_eqv (norm_respects hT)) ?_
  generalize hu : (⟨R.ofQ (mq 2) * z.im, R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)⟩ : Cx) = u
  have hure : R.Eqv u.re (R.ofQ (mq 2) * z.im) := by rw [← hu]; exact R.eqv_refl _
  have huim : R.Eqv u.im (R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)) := by rw [← hu]; exact R.eqv_refl _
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
  have hd := A.dec u him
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
  have hN := norm_nonneg (A.H u)
  have h3 : R.Le (norm (A.H u) * (R.ofQ (mq (N + 1) * mq (N + 1)) * R.ofQ (mq (N + 1) * mq (N + 1)))) (R.ofQ (mq A.CH)) :=
    R.le_trans (R.mul_le_mul_left' hN hYY) hd
  generalize norm (A.H u) = X at h3 hN
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.mul (.var 0) (.mul (.const (mq (N + 1) * mq (N + 1))) (.const (mq (N + 1) * mq (N + 1)))))
      (.const (invSucc N * invSucc N * (invSucc N * invSucc N)))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_nonneg h3 (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
      (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq A.CH)) (.const (invSucc N * invSucc N * (invSucc N * invSucc N))))
    (e2 := .const (mq A.CH * (invSucc N * invSucc N * (invSucc N * invSucc N)))) fun v => by qrc

/-- **The Weil contour integral** `∮_{∂(rWk G)} (adW A)·ξ′·kern(ξ)`. -/
abbrev gwindW (A : AdmW) {k Kg : Nat} (G : WSide k Kg) : Cx :=
  windh ((adWEnt A).holo (rWk_bd G)) (xiHolo (rWk_bd G)) (mWk G) (rWk_bd G)

theorem gwFh_resp (A : AdmW) (m : Nat) {a b : Cx} (e : Eqv a b) : Eqv (wFh (adW A) Xi Xid m a) (wFh (adW A) Xi Xid m b) :=
  mul_respects ((adWEnt A).eF e) (mul_respects (Xid_respects e) (kern_respects 0 0 m (Xi_respects e)))

theorem gbotW_pt (A : AdmW) {k Kg : Nat} (G : WSide k Kg) (t : R) :
    R.Le (norm (wFh (adW A) Xi Xid (mWk G) (hp (rWk G).y1 (rWk G).x1 (rWk G).x2 t)))
      (R.ofQ (mq (A.CH * Kg) * (invSucc k * invSucc k))) := by
  have hre1 : R.Le (R.ofQ (-invSucc 3)) (R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t) := R.clampQ_lo _ _ _
  have hre2 : R.Le (R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t) (R.ofQ (invSucc 3 + invSucc 1)) :=
    R.clampQ_hi (by decide) _
  have him : R.Le (R.ofQ (mq (k + 1))) (R.abs (R.ofQ (-G.y))) :=
    R.le_trans (R.ofQ_le (G.ylo)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (G.y))
      (e2 := .neg (.const (-G.y))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring))
      (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))))
  have hW := gW_hz4 A (z := ⟨R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t, R.ofQ (-G.y)⟩) (N := k) hre1 hre2 him
  have hl := G.low _ hre1 hre2
  have hc : R.Le (R.ofQ (invSucc (cWk G))) (norm (Xi ⟨R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t, R.ofQ (-G.y)⟩)) :=
    R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) hl
  have hk := kern0_inv (Nat.le_refl (2 * (2 * cWk G + 1) + 1)) hc
  have hd := G.ld _ hre1 hre2 ⟨cWk G, hc⟩
  show R.Le (norm ((adW A) ⟨R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t, R.ofQ (-G.y)⟩ *
    (Xid ⟨R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t, R.ofQ (-G.y)⟩ *
      kern 0 0 (2 * (2 * cWk G + 1) + 1 + 1) (Xi ⟨R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t, R.ofQ (-G.y)⟩)))) _
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hW (R.le_of_eqv_of_le (norm_respects
    (mul_respects (eqv_refl _) hk)) hd) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (Q.mul_nonneg
      (invSucc_nonneg _) (invSucc_nonneg _)) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))) (norm_nonneg _))
    (R.le_of_eqv ?_))
  generalize A.CH = c
  generalize Kg = K
  exact RE.eqv [] (e1 := .mul (.const (mq c * (invSucc k * invSucc k * (invSucc k * invSucc k)))) (.const (mq (K * (k + 1) * (k + 1)))))
    (e2 := .const (mq (c * K) * (invSucc k * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem gbotW_bd (A : AdmW) {k Kg : Nat} (G : WSide k Kg) :
    R.Le (norm (intI (fun t => wFh (adW A) Xi Xid (mWk G) (hp (rWk G).y1 (rWk G).x1 (rWk G).x2 t))
        (hp_uci (ucs_wFh ((adWEnt A).holo (rWk_bd G)) (xiHolo (rWk_bd G)) (mWk G)).2 (Q.le_refl _)
          (Q.le_of_lt (rWk G).hy) (k + 2)) (rWk_bd G).x1 (rWk_bd G).x2))
      (R.ofQ (mq (2 * (A.CH * Kg)) * (invSucc k * invSucc k))) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq (A.CH * Kg) * (invSucc k * invSucc k))) :=
    R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  have hb := intI_bound_R (hp_uci (ucs_wFh ((adWEnt A).holo (rWk_bd G)) (xiHolo (rWk_bd G)) (mWk G)).2 (Q.le_refl _)
          (Q.le_of_lt (rWk G).hy) (k + 2)) (rWk_bd G).x1 (rWk_bd G).x2 hc (fun y _ => (gbotW_pt A) G y)
  exact R.le_trans hb (R.le_of_eqv (R.eqv_trans (len1W _) (two_cq _ _)))

theorem grightW_k (A : AdmW) {k Kg : Nat} (G : WSide k Kg) :
    Eqv (intI (fun t => wFh (adW A) Xi Xid (mWk G) (vp (rWk G).x2 (rWk G).y1 (rWk G).y2 t) * cI)
        (vp_uci (ucs_wFh ((adWEnt A).holo (rWk_bd G)) (xiHolo (rWk_bd G)) (mWk G)).2 (Q.le_of_lt (rWk G).hx)
          (Q.le_refl _) (k + 2)) (rWk_bd G).y1 (rWk_bd G).y2)
      (cI * intI (gedgeF A) ((gedgeF_loc A).2 (k + 2)) (wqabs_ny G) (wqabs_y G)) := by
  have U := locuc_cmul cI (gedgeF_loc A).2
  refine eqv_trans (intI_congr_on _ (U (k + 2)) (rWk_bd G).y1 (rWk_bd G).y2 (wqabs_ny G) (wqabs_y G)
    (Q.le_of_lt (ylt_k G)) fun q h0 h1 => ?_) (intI_cmul cI ((gedgeF_loc A).2 (k + 2)) (U (k + 2)) _ _)
  have ev : Eqv (vp (rWk G).x2 (rWk G).y1 (rWk G).y2 (R.ofQ q)) (rE (R.ofQ q)) := ⟨R.eqv_refl _, clamp_self h0 h1⟩
  have hq : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq (k + 2))) := R.abs_ofQ_le (Q.abs_le_between (wqabs_ny G) (wqabs_y G) h0 h1)
  have hX : R.Le (R.ofQ (invSucc (cWk G))) (norm (Xi (rE (R.ofQ q)))) :=
    R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (xiE_low hq)
  exact eqv_trans (mul_respects (eqv_trans ((gwFh_resp A) _ ev) (gwFh_split A (Nat.le_refl _) _ hX)) (eqv_refl _)) (mul_comm _ _)

/-- The threshold height index for precision `n`. -/
abbrev gkW (A : AdmW) (n : Nat) : Nat := dμ (2 * (gedgeF_dec A).1) 0 n + n

/-- **The Weil contour integral at good heights converges to the arithmetic side**: for `k ≥ (gkW A) n`,
  `‖∮_{∂(rWk G)} (adW A) ξ′/ξ − 2i·(gWArith A)‖ ≤ (8 + 16 K_F + 4·A.CH·K)/(n+1)`. -/
theorem gwindW_lim (A : AdmW) {k Kg : Nat} (G : WSide k Kg) {n : Nat} (hk : (gkW A) n ≤ k) :
    R.Le (norm ((gwindW A) G + -(cI * (gWArith A) + cI * (gWArith A))))
      (R.ofQ (mq (8 + 16 * (gedgeF_dec A).1 + 4 * (A.CH * Kg)) * invSucc n)) := by
  have sym := gwindh_sym A (r := rWk G) (show Q.Eqv (hfQ - (invSucc 3 + invSucc 1)) (-invSucc 3) by decide)
    (show Q.Eqv (hfQ - -invSucc 3) (invSucc 3 + invSucc 1) by decide) (wys (G.y)) (wys' (G.y)) (rWk_bd G) (mWk G)
  have e := eqv_trans sym (add_respects (add_respects (eqv_refl _) ((grightW_k A) G)) (add_respects (eqv_refl _) ((grightW_k A) G)))
  have tr := edge_trunc (gedgeF_loc A).2 (gedgeF_dec A).2 G hk
  have hIW : R.Le (norm (intI (gedgeF A) ((gedgeF_loc A).2 (k + 2)) (wqabs_ny G) (wqabs_y G) + -(gWArith A)))
      (R.ofQ (mq (4 + 8 * (gedgeF_dec A).1) * invSucc n)) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm (gedgeF_int A))))
      (iw_alg _ _))) (R.le_of_eqv_of_le (norm_neg _) tr)
  have hB := (gbotW_bd A) G
  have hkn : Q.Le (invSucc k * invSucc k) (invSucc n) :=
    Q.le_trans (Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg k) (invSucc_le_one k))
      (Q.le_of_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; iring))) (invSucc_anti (by unfold gkW at hk; omega))
  have hB' := R.le_trans hB (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg (2 * (A.CH * Kg))) hkn))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects e (eqv_refl _)) (wl_alg _ _ _ _)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_mul_cI _) hIW) (R.le_trans (norm_mul_cI _) hIW))) (R.le_trans (norm_add_le _ _)
      (R.add_le_add hB' hB'))) (R.le_of_eqv (wl_const _ _ _))))

/-- **The limit with heights known to exist**: if every unit interval `[k+1, k+2)`, `k ≥ 1`, contains a good height (as a
  proposition), then for `k ≥ (gkW A) n` some symmetric rectangle `R_y`, `y ∈ [k+1, k+2)`, has
  `‖∮_{∂R_y} (adW A) ξ′/ξ − 2i·(gWArith A)‖ ≤ (8 + 16K_F + 4·A.CH·K)/(n+1)`. -/
theorem gkW_pos (A : AdmW) (n : Nat) : 1 ≤ (gkW A) n :=
  Nat.le_trans (Nat.pow_pos (Nat.succ_pos _)) (Nat.le_add_right _ _)

theorem gwindW_lim_ex (A : AdmW) {Kg : Nat} (hG : ∀ k, 1 ≤ k → Nonempty (WSide k Kg)) {n k : Nat} (hk : (gkW A) n ≤ k) :
    ∃ G : WSide k Kg, R.Le (norm ((gwindW A) G + -(cI * (gWArith A) + cI * (gWArith A))))
      (R.ofQ (mq (8 + 16 * (gedgeF_dec A).1 + 4 * (A.CH * Kg)) * invSucc n)) :=
  match hG k (Nat.le_trans ((gkW_pos A) n) hk) with
  | ⟨G⟩ => ⟨G, (gwindW_lim A) G hk⟩

/-- **The contour integral at a good height as a sum over certified zeros.** -/
theorem gwindW_zeros (A : AdmW) {k Kg : Nat} (G : WSide k Kg) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, (rWk G).In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {Asep : Nat}
    (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt (rWk G) (k + 2)) (h0s : ∀ i, i < n → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc Asep)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hc : c ≤ cWk G) (hlow : BdLowF (rWk G) Xi c)
    (hn : Eqv (windI (xiHolo (rWk_bd G)) (2 * (2 * c + 1) + 1 + 1) (rWk_bd G)) (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv ((gwindW A) G) (c2pi * sumW (adW A) zs n) :=
  eqv_trans (windh_mod ((adWEnt A).holo (rWk_bd G)) (xiHolo (rWk_bd G)) (c := c) (E1 := 2 * (2 * cWk G + 1) + 1)
      (E2 := 2 * (2 * c + 1) + 1) (by omega) (Nat.le_refl _) (rWk_bd G) hlow)
    (gwindh_W A (rWk_bd G) (Nat.le_add_left 1 (k + 1)) hin n hMB zs h0s hap hlow hn)

/-- **The sum over certified zeros converges to the arithmetic side** (`c2pi` form). -/
theorem gzerosW_lim (A : AdmW) {k Kg : Nat} (G : WSide k Kg) {n' : Nat} (hk : (gkW A) n' ≤ k) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, (rWk G).In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {Asep : Nat}
    (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt (rWk G) (k + 2)) (h0s : ∀ i, i < n → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc Asep)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hc : c ≤ cWk G) (hlow : BdLowF (rWk G) Xi c)
    (hn : Eqv (windI (xiHolo (rWk_bd G)) (2 * (2 * c + 1) + 1 + 1) (rWk_bd G)) (c2pi * ofR (R.ofQ (mq n)))) :
    R.Le (norm (c2pi * sumW (adW A) zs n + -(cI * (gWArith A) + cI * (gWArith A))))
      (R.ofQ (mq (8 + 16 * (gedgeF_dec A).1 + 4 * (A.CH * Kg)) * invSucc n')) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm ((gwindW_zeros A) G hin n hMB zs h0s hap hc hlow hn))
    (eqv_refl _))) ((gwindW_lim A) G hk)

/-- **`‖π·Σ_{i<n} (adW A)(zᵢ) − (gWArith A)‖ ≤ (8 + 16K_F + 4·A.CH·K)/(n′+1)`** for certified zero lists at good heights `k ≥ (gkW A) n′`. -/
theorem gzerosW_pi (A : AdmW) {k Kg : Nat} (G : WSide k Kg) {n' : Nat} (hk : (gkW A) n' ≤ k) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, (rWk G).In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {Asep : Nat}
    (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt (rWk G) (k + 2)) (h0s : ∀ i, i < n → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc Asep)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hc : c ≤ cWk G) (hlow : BdLowF (rWk G) Xi c)
    (hn : Eqv (windI (xiHolo (rWk_bd G)) (2 * (2 * c + 1) + 1 + 1) (rWk_bd G)) (c2pi * ofR (R.ofQ (mq n)))) :
    R.Le (norm (ofR R.pi * sumW (adW A) zs n + -(gWArith A)))
      (R.ofQ (mq (8 + 16 * (gedgeF_dec A).1 + 4 * (A.CH * Kg)) * invSucc n')) := by
  have h := (gzerosW_lim A) G hk hin n hMB zs h0s hap hc hlow hn
  refine R.le_of_eqv_of_le (norm_respects (pi_form_alg _ _)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (R.mul_le_mul_nonneg cneg_half_norm (norm_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv
      [norm (c2pi * sumW (adW A) zs n + -(cI * (gWArith A) + cI * (gWArith A)))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
      fun v => by qrc)) h)))

/-- **The Weil explicit formula along good heights for `ζ`**: if every `[k+1, k+2)` contains a good height for `ζ`
  (as a proposition), the contour integrals at those heights converge to `2i·(gWArith A)`. -/
theorem gwindW_lim_z (A : AdmW) {K : Nat} (hZ : ∀ k, 1 ≤ k → Nonempty (ZSide k K)) {n k : Nat} (hk : (gkW A) n ≤ k) :
    ∃ G : WSide k (KZw K), R.Le (norm ((gwindW A) G + -(cI * (gWArith A) + cI * (gWArith A))))
      (R.ofQ (mq (8 + 16 * (gedgeF_dec A).1 + 4 * (A.CH * KZw K)) * invSucc n)) :=
  (gwindW_lim_ex A) (fun k hk1 => match hZ k hk1 with | ⟨Z⟩ => ⟨wside_of_zside Z⟩) hk

/-- **The Weil explicit formula, unconditionally**: there is one constant `K` such that for every precision `n` and
  every `k ≥ (gkW A) n` some symmetric rectangle `[−1/4, 3/4] × [−y, y]`, `y ∈ [k+1, k+2)`, has
  `‖∮ (adW A) ξ′/ξ dw − 2i·(gWArith A)‖ ≤ (8 + 16K_F + 4·A.CH·KZw K)/(n+1)`, i.e. `(1/2πi)∮ → (gWArith A)/π` along good heights. -/
theorem gweil_explicit (A : AdmW) : ∃ K : Nat, ∀ n k, (gkW A) n ≤ k → ∃ G : WSide k (KZw K),
    R.Le (norm ((gwindW A) G + -(cI * (gWArith A) + cI * (gWArith A)))) (R.ofQ (mq (8 + 16 * (gedgeF_dec A).1 + 4 * (A.CH * KZw K)) * invSucc n)) :=
  match zside_exists with
  | ⟨K, hK⟩ => ⟨K, fun _ _ hk => (gwindW_lim_z A) hK hk⟩

end Cx

end TDLean.Constructive
