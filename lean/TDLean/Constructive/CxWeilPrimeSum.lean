/-
  TDLean.Constructive.CxWeilPrimeSum -- **the explicit formula, step 3: the prime sum on the right edge**
  (Move 7, stage 3; W862).

  On `Re w = 3/4` the Dirichlet series `L(2w) = −ζ′/ζ(2w) = Σ Λ(n) n^{−2w}` (`Cx.Lam`) against the weight:
  * `Cx.tfW_rE_bd`: `‖tfW(3/4 + it)‖ ≤ 8C²/(n+1)²` for `|t| ≥ n` (`Cx.tfH_decay`);
  * `Cx.wpF_tpb`: the terms `Λ(m+1)·tfW·(m+1)^{−2w}` satisfy the product bound of `Cx.LInt_tsum`;
  * `Cx.wpF_sum`: their sum is `tfW(3/4 + it)·L(3/2 + 2it)`;
  * **`Cx.prime_sum`**: `∫_ℝ tfW(3/4 + it)·L(3/2 + 2it) dt = Σ_{n ≤ 7} wPrimeT(n)` with the named terms
    **`Cx.wPrimeT m = Λ(m+1)·e^{−log(m+1)/2}·π·g(log(m+1))`** (`g = Cx.gSpl`, the cubic B-spline), i.e.
    `π·Λ(n)·g(log n)/√n`; the terms with `n ≥ 8` vanish because `g = 0` beyond `2`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilPrime
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The weight on the right edge -/

theorem e2_le8' : R.Le (R.exp (R.abs (R.ofQ (mq 1)) + R.abs (R.ofQ (mq 1)))) (R.ofQ (mq 8)) :=
  R.le_trans (R.le_of_eqv (R.exp_respects (R.eqv_trans (R.add_respects (R.abs_ofQ_eqv _) (R.abs_ofQ_eqv _))
    (RE.eqv [] (e1 := .add (.const (Q.abs (mq 1))) (.const (Q.abs (mq 1)))) (e2 := .const (mq 2)) fun v => by
      simp only [RE.ev]; decide)))) e2_le8

/-- The decay constant of the weight on the right edge. -/
abbrev CW : Nat := tfC * tfC * 8

/-- **`‖tfW(3/4 + it)‖ ≤ 8C²/(n+1)²`** for `|t| ≥ n`. -/
theorem tfW_rE_bd {t : R} {n : Nat} (hn : R.Le (R.ofQ (mq n)) (R.abs t)) :
    R.Le (norm (tfW (rE t))) (R.ofQ (mq CW * (invSucc n * invSucc n))) := by
  refine R.le_trans (R.le_of_eqv (norm_respects (tfW_rE t))) ?_
  generalize hz : (⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ : Cx) = z
  have hd := tfH_decay z
  have hzre : R.Eqv z.re (R.ofQ (qr 2 0) * -t) := by rw [← hz]; exact R.eqv_refl _
  have hzim : R.Eqv z.im (R.ofQ (mq 1)) := by rw [← hz]; exact R.eqv_refl _
  have hB : R.Le (R.ofQ (mq (tfC * tfC)) * R.exp (R.abs z.im + R.abs z.im)) (R.ofQ (mq CW)) := by
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.le_of_eqv (R.exp_respects
      (R.add_respects (R.abs_respects hzim) (R.abs_respects hzim)))) e2_le8')) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (mq (tfC * tfC))) (.const (mq 8))) (e2 := .const (mq CW)) fun v => by
      simp only [RE.ev]; unfold CW; generalize tfC = c; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den,
        Int.natCast_mul]; push_cast; iring
  -- `(n+1)² ≤ (1 + x²)²`
  have hx2 : R.Le (R.ofQ (mq n * mq n)) (z.re * z.re) := by
    have e1 : R.Eqv (R.abs z.re) (R.ofQ (mq 2) * R.abs t) :=
      R.eqv_trans (R.abs_respects hzre) (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_trans (R.abs_ofQ_eqv _)
        (R.ofQ_eqv (show Q.Eqv (Q.abs (qr 2 0)) (mq 2) by decide))) (R.abs_neg_eqv t)))
    have e2 : R.Le (R.abs t) (R.ofQ (mq 2) * R.abs t) := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.abs t] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.abs_nonneg t))) (R.le_of_eqv
        (RE.eqv [R.abs t] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc))
    exact sq_ge (ofInt_nonneg _) (R.le_trans hn (R.le_trans e2 (R.le_of_eqv (R.eqv_symm e1))))
  have hq : Q.Le (mq (n + 1)) (1 + mq n * mq n) :=
    Q.le_trans (mq_le_of (Nat.add_le_add_right (Nat.le_mul_self n) 1)) (Q.le_of_eqv (by
      unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring))
  have h1 : R.Le (R.ofQ (mq (n + 1))) (R.ofQ 1 + z.re * z.re) :=
    R.le_trans (R.le_trans (R.ofQ_le hq) (R.le_of_eqv (R.eqv_symm R.ofQ_add))) (R.add_le_add (R.le_refl _) hx2)
  have hP0 : R.Le (R.ofQ 0) (R.ofQ (mq (n + 1))) := R.ofQ_le (ofInt_nonneg _)
  have hP : R.Le (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))) ((R.ofQ 1 + z.re * z.re) * (R.ofQ 1 + z.re * z.re)) :=
    rmul_le2 h1 h1 (R.le_trans hP0 h1) hP0
  have hN := norm_nonneg (tfH z)
  have h2 : R.Le (norm (tfH z) * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))) (R.ofQ (mq CW)) :=
    R.le_trans (R.mul_le_mul_left' hN hP) (R.le_trans hd hB)
  generalize norm (tfH z) = X at h2 hN ⊢
  have e : R.Eqv X (X * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))) * R.ofQ (invSucc n * invSucc n)) :=
    RE.eqv [X] (e1 := .var 0) (e2 := .mul (.mul (.var 0) (.mul (.const (mq (n + 1))) (.const (mq (n + 1)))))
      (.const (invSucc n * invSucc n))) fun v => by qrc
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_nonneg h2 (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _)
    (invSucc_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq CW)) (.const (invSucc n * invSucc n))) (e2 := .const (mq CW * (invSucc n * invSucc n)))
    fun v => by qrc

/-! ## The terms -/

/-- `Λ(m+1)·tfW(3/4 + it)·(m+1)^{−2w}`. -/
abbrev wpF (m : Nat) (t : R) : Cx := ofR (R.vonM (m + 1)) * (tfW (rE t) * npow (rE t + rE t) m)

theorem zh_rE (t : R) : ZHalf 1 (rE t + rE t) :=
  R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 1)))
    (e2 := .add (.const (invSucc 3 + invSucc 1)) (.const (invSucc 3 + invSucc 1))) fun v => by simp only [RE.ev]; decide)

theorem wpF_lam (m : Nat) (t : R) : Eqv (wpF m t) (tfW (rE t) * lamT (rE t + rE t) m) :=
  CE.eqv [ofR (R.vonM (m + 1)), tfW (rE t), npow (rE t + rE t) m] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering)

/-- **The product bound** for the prime terms. -/
theorem wpF_tpb : TPB wpF (CW * (2 * (8 * 1 + 8))) (2 * 1 + 1) := by
  intro m n t hn
  refine R.le_trans (R.le_of_eqv (norm_respects (wpF_lam m t))) (R.le_trans (norm_mul_le _ _) ?_)
  have a := tfW_rE_bd hn
  have b := lamT_bound (zh_rE t) m
  refine R.le_trans (rmul_le2 a b (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _)
    (invSucc_nonneg _)))) (norm_nonneg _)) (R.le_of_eqv ?_)
  generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * 1 + 1))) m = P
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv n)))
  exact RE.eqv [P] (e1 := .mul (.const (mq CW * (invSucc n * invSucc n))) (.mul (.const (mq (2 * (8 * 1 + 8)))) (.var 0)))
    (e2 := .mul (.mul (.const (mq (CW * (2 * (8 * 1 + 8))))) (.var 0)) (.const (invSucc n * invSucc n))) fun v => by
      simp only [RE.ev]; generalize CW = c; generalize v 0 = x; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- Line data of one term. -/
def wpF_loc (m : Nat) : (ω : Nat → Nat → Nat) ×' LocUC (wpF m) ω :=
  have U := locuc_cmul (ofR (R.vonM (m + 1))) (locuc_cmul (ofR (R.exp (-(R.lnat m * R.ofQ (invSucc 1)))))
    (locuc_neg (locuc_sc2 (hl_loc (lnat_absB m)).2)))
  ⟨_, locuc_congr (fun t => mul_respects (eqv_refl _) (eqv_symm (wP_point t m))) U⟩

/-- **`Σ_m Λ(m+1)·tfW·(m+1)^{−2w} = tfW·L(2w)`** pointwise. -/
theorem wpF_sum (t : R) : Eqv (tsumF wpF wpF_tpb t) (tfW (rE t) * Lam 1 (rE t + rE t) (zh_rE t)) := by
  refine eqv_trans (dLim_congr _ (lamT_bound (zh_rE t) |> fun hb => dbound_cmul_tfW hb) fun m => wpF_lam m t) ?_
  exact dLim_cmul _ (lamT_bound (zh_rE t)) _
where
  dbound_cmul_tfW {t : R} (hb : DBound (lamT (rE t + rE t)) (2 * (8 * 1 + 8)) (2 * 1 + 1)) :
      DBound (fun m => tfW (rE t) * lamT (rE t + rE t) m) (cxM (tfW (rE t)) * (2 * (8 * 1 + 8))) (2 * 1 + 1) :=
    fun m => R.le_trans (norm_mul_le_of (norm_le_cxM _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hb m))
      (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * 1 + 1))) m]
        (e1 := .mul (.const (mq (cxM (tfW (rE t))))) (.mul (.const (mq (2 * (8 * 1 + 8)))) (.var 0)))
        (e2 := .mul (.const (mq (cxM (tfW (rE t)) * (2 * (8 * 1 + 8))))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize cxM (tfW (rE t)) = c; generalize v 0 = x; unfold Q.Eqv mq ofInt
          simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring)))

/-! ## The value -/

/-- **The named prime term** `wPrimeT m = Λ(m+1)·e^{−log(m+1)/2}·π·g(log(m+1))`. -/
abbrev wPrimeT (m : Nat) : R :=
  R.vonM (m + 1) * R.exp (-(R.lnat m * R.ofQ (invSucc 1))) * R.pi * gSpl (R.lnat m)

theorem ofR_mulc (x y : R) : Eqv (ofR x * ofR y) (ofR (x * y)) :=
  ⟨RE.eqv [x, y] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .mul (.var 0) (.var 1))
      fun v => by qrc,
    RE.eqv [x, y] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (e2 := .const 0) fun v => by qrc⟩

theorem wP_val_gen (a b p g : R) :
    Eqv (ofR a * (ofR b * (ofR (R.ofQ (invSucc 1)) * ofR (R.ofQ (mq 2) * p * g)))) (ofR (a * b * p * g)) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) (ofR_mulc _ _)) (ofR_mulc _ _)))
    (eqv_trans (ofR_mulc _ _) ⟨RE.eqv [a, b, g, p] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.const (invSucc 1))
      (.mul (.mul (.const (mq 2)) (.var 3)) (.var 2))))) (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.var 2))
      fun v => by qrc, R.eqv_refl _⟩)

theorem wP_val (m : Nat) :
    Eqv (ofR (R.vonM (m + 1)) * (ofR (R.exp (-(R.lnat m * R.ofQ (invSucc 1)))) *
      (ofR (R.ofQ (invSucc 1)) * ofR (R.ofQ (mq 2) * R.pi * gSpl (R.lnat m))))) (ofR (wPrimeT m)) :=
  wP_val_gen _ _ _ _

/-- `g(log n) = 0` for `n ≥ 8`. -/
theorem gSpl_big {m : Nat} (hm : 7 ≤ m) : R.Eqv (gSpl (R.lnat m)) (R.ofQ 0) := by
  have h0 := R.lnat_nonneg m
  have h2 : R.Le (R.ofQ (mq 2)) (R.lnat m) := R.le_trans (lnat_ge_of (d := 7) (R.le_trans e2_le8 (R.ofQ_le (by decide))))
    (R.lnat_le hm)
  have p0 := mneg_pos h0
  have p1 := mneg_pos (shift_ge (c := 1) (R.le_trans (R.ofQ_le (by decide)) h0))
  have p2 := mneg_pos (shift_ge (c := -1) (R.le_trans (R.ofQ_le (by decide)) h2))
  have p3 := mneg_pos (shift_ge (c := mq 2) (R.le_trans (R.ofQ_le (by decide)) h0))
  have p4 := mneg_pos (shift_ge (c := -mq 2) (R.le_trans (R.ofQ_le (by decide)) h2))
  show R.Eqv (gSum (mneg (R.lnat m)) (mneg (R.lnat m + R.ofQ 1)) (mneg (R.lnat m + R.ofQ (-1)))
    (mneg (R.lnat m + R.ofQ (mq 2))) (mneg (R.lnat m + R.ofQ (-mq 2)))) _
  generalize mneg (R.lnat m) = n0 at p0; generalize mneg (R.lnat m + R.ofQ 1) = n1 at p1
  generalize mneg (R.lnat m + R.ofQ (-1)) = n2 at p2; generalize mneg (R.lnat m + R.ofQ (mq 2)) = n3 at p3
  generalize mneg (R.lnat m + R.ofQ (-mq 2)) = n4 at p4
  have c : ∀ {x : R}, R.Eqv x (R.ofQ 0) → R.Eqv (spCub x) (R.ofQ 0) := fun h =>
    R.eqv_trans (R.mul_respects (R.neg_respects (R.mul_respects (R.mul_respects h h) h)) (R.eqv_refl _))
      (RE.eqv [] (e1 := .mul (.neg (.mul (.mul (.const 0) (.const 0)) (.const 0))) (.const (invSucc 5))) (e2 := .const 0)
        fun v => by simp only [RE.ev]; decide)
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (c p0))
    (R.mul_respects (R.eqv_refl _) (c p1))) (R.mul_respects (R.eqv_refl _) (c p2))) (c p3)) (c p4)) ?_
  exact RE.eqv [] (e1 := .add (.add (.add (.add (.mul (.const (mq 6)) (.const 0)) (.mul (.const (-mq 4)) (.const 0)))
    (.mul (.const (-mq 4)) (.const 0))) (.const 0)) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide

/-- A series with finitely many nonzero terms. -/
theorem dLim_fin {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) {M : Nat} (hz : ∀ m, M < m → Eqv (f m) (ofR (R.ofQ 0))) :
    Eqv (dLim f hf) (dsum f M) := by
  have hs : ∀ N, M ≤ N → Eqv (dsum f N) (dsum f M) := by
    intro N hN
    induction N with
    | zero => have : M = 0 := Nat.le_zero.mp hN; subst this; exact eqv_refl _
    | succ N ih =>
      cases Nat.lt_or_ge M (N + 1) with
      | inl h => exact eqv_trans (add_respects (ih (Nat.le_of_lt_succ h)) (hz _ h)) (add_zero_c _)
      | inr h => have : M = N + 1 := Nat.le_antisymm hN h; subst this; exact eqv_refl _
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 2) fun k => ?_)
  have s := dLim_spec hf k (M + dμ K j k) (Nat.le_add_left _ _)
  refine R.le_trans (R.le_of_eqv (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects
    (eqv_symm (hs _ (Nat.le_add_right _ _))))) (CE.eqv [dLim f hf, dsum f (M + dμ K j k)]
      (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0))))
      (fun v => by cering) (fun v => by cering))))) (R.le_trans (R.le_of_eqv (norm_neg _)) (R.le_trans s ?_))
  exact R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc k)) (.const (invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by qrc)
where
  add_zero_c (a : Cx) : Eqv (a + ofR (R.ofQ 0)) a :=
    CE.eqv [a] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

/-- **The prime sum on the right edge**: `∫_ℝ tfW(3/4 + it)·L(3/2 + 2it) dt = Σ_{m ≤ 6} wPrimeT m`. -/
theorem prime_sum {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun t => tfW (rE t) * Lam 1 (rE t + rE t) (zh_rE t)) ω)
    (hD : TDecay (fun t => tfW (rE t) * Lam 1 (rE t + rE t) (zh_rE t)) K) :
    Eqv (LInt _ hU hD) (dsum (fun m => ofR (wPrimeT m)) 6) := by
  have hUm : ∀ m, LocUC (wpF m) (wpF_loc m).1 := fun m => (wpF_loc m).2
  have c1 := LInt_congr hU hD (locuc_tsum hUm wpF_tpb) (tdecay_tsum wpF_tpb) (fun t => eqv_symm (wpF_sum t))
  have c2 := LInt_tsum hUm wpF_tpb
  refine eqv_trans c1 (eqv_trans c2 ?_)
  have hval : ∀ m, Eqv (LInt (wpF m) (hUm m) (tdecay_m wpF_tpb m)) (ofR (wPrimeT m)) := by
    intro m
    have U0 := locuc_neg (locuc_sc2 (hl_loc (lnat_absB m)).2)
    have D0 := decay_neg (decay_sc2 (hl_dec (lnat_absB m)).2)
    have Up := locuc_congr (fun t => eqv_symm (wP_point t m)) (locuc_cmul (ofR (R.exp (-(R.lnat m * R.ofQ (invSucc 1))))) U0)
    have Dp := decay_congr (fun t => eqv_symm (wP_point t m)) (decay_cmul (ofR (R.exp (-(R.lnat m * R.ofQ (invSucc 1))))) D0)
    have k1 := LInt_cmul (ofR (R.vonM (m + 1))) Up Dp (hUm m) (tdecay_m wpF_tpb m)
    exact eqv_trans k1 (eqv_trans (mul_respects (eqv_refl _) (prime_line m Up Dp)) (wP_val m))
  refine eqv_trans (dLim_congr _ (dbound_of hval (lint_dbound hUm wpF_tpb)) hval) ?_
  refine dLim_fin _ fun m hm => ?_
  show Eqv (ofR (R.vonM (m + 1) * R.exp (-(R.lnat m * R.ofQ (invSucc 1))) * R.pi * gSpl (R.lnat m))) _
  exact ⟨R.eqv_trans (R.mul_respects (R.eqv_refl _) (gSpl_big (by omega))) (RE.eqv [R.vonM (m + 1) *
    R.exp (-(R.lnat m * R.ofQ (invSucc 1))) * R.pi] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qrc),
    R.eqv_refl _⟩
where
  dbound_of {f g : Nat → Cx} {K j : Nat} (h : ∀ m, Eqv (f m) (g m)) (hf : DBound f K j) : DBound g K j :=
    fun m => R.le_of_eqv_of_le (norm_respects (eqv_symm (h m))) (hf m)

end Cx

end TDLean.Constructive
