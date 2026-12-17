/-
  TDLean.Constructive.CxLiCoef -- **W1046: geometric bounds for the Taylor coefficients of ξ and φ** (move 14, L3).

  For every `p`, with `β = 1/(2(p+1))`:

  * `Cx.lc_mom_bd`: `‖m_k(v)‖ ≤ 4·K_{p+1}(v)·k!·(p+1)^{−k}` (from `uᵏ ≤ k!(p+1)^{−k}e^{(p+1)u}` and the decay of
    `G_v`);
  * `Cx.lc_xiL_bd`: `|L_k| ≤ G_p βᵏ`;
  * **`Cx.lc_xiA_bd`**: `|a_{i+1}| ≤ A_p β^{i+1}` — `ξ` is entire, with explicit constants;
  * `Cx.lc_binom`: the binomial theorem `Σ_{j ≤ K} C(K,j) xʲ = (1+x)^K` in `R`;
  * **`Cx.lc_cPhi_bd`**: `|c_{k+1}| ≤ A_p β (1+β)ᵏ` for the coefficients of `φ(z) = ξ(1/(1−z))`.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiXiSer
import TDLean.Constructive.CxLiInv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Powers against exponentials -/

theorem lc_pq_inv (p : Nat) : ∀ k, Q.Eqv (liPq (invSucc p) k * liPq (mq (p + 1)) k) 1
  | 0 => by show Q.Eqv (1 * 1) 1; decide
  | k + 1 => by
    have ih := lc_pq_inv p k
    show Q.Eqv (liPq (invSucc p) k * invSucc p * (liPq (mq (p + 1)) k * mq (p + 1))) 1
    refine Q.eqv_trans ?_ (Q.eqv_trans (Q.mul_respects ih (Q.eqv_refl (invSucc p * mq (p + 1)))) ?_)
    · unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring
    · unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem lc_pq_mul (a b : Q) : ∀ k, Q.Eqv (liPq a k * liPq b k) (liPq (a * b) k)
  | 0 => by show Q.Eqv (1 * 1) 1; decide
  | k + 1 => by
    have ih := lc_pq_mul a b k
    show Q.Eqv (liPq a k * a * (liPq b k * b)) (liPq (a * b) k * (a * b))
    refine Q.eqv_trans ?_ (Q.mul_respects ih (Q.eqv_refl _))
    unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring

/-- **`uᵏ ≤ k!(p+1)^{−k} e^{(p+1)u}`** for `u ≥ 0`. -/
theorem lc_pw_fact (p : Nat) {x : R} (hx : R.Le (R.ofQ 0) x) (k : Nat) :
    R.Le (R.pw x k) (R.ofQ (mq (fact k) * liPq (invSucc p) k) * R.exp (R.ofQ (mq (p + 1)) * x)) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq (p + 1)) * x) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hx
  have hf := pw_le_fact_exp hc k
  have hq0 : Q.Le 0 (liPq (invSucc p) k) := ls_pq_nonneg (invSucc_nonneg p) k
  have e : R.Eqv (R.pw x k) (R.ofQ (liPq (invSucc p) k) * R.pw (R.ofQ (mq (p + 1)) * x) k) := by
    refine R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (ls_pw_mulQ _ x k)) (R.eqv_trans
      (RE.eqv [R.pw x k] (e1 := .mul (.const (liPq (invSucc p) k)) (.mul (.const (liPq (mq (p + 1)) k)) (.var 0)))
        (e2 := .mul (.const (liPq (invSucc p) k * liPq (mq (p + 1)) k)) (.var 0)) fun v => by qrc)
      (R.eqv_trans (R.mul_respects (R.ofQ_eqv (lc_pq_inv p k)) (R.eqv_refl _)) (RE.eqv [R.pw x k]
        (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc))))
  refine R.le_of_eqv_of_le e (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hq0) hf) (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (R.ofQ (mq (p + 1)) * x)]
    (e1 := .mul (.const (liPq (invSucc p) k)) (.mul (.const (mq (fact k))) (.var 0)))
    (e2 := .mul (.const (mq (fact k) * liPq (invSucc p) k)) (.var 0)) fun v => by qrc

/-- **The moment bound** `‖m_k(v)‖ ≤ 4·K·k!·(p+1)^{−k}`. -/
theorem lc_mom_bd (v : Cx) (p k : Nat) :
    R.Le (norm (liMom v k)) (R.ofQ (mq (fact k) * liPq (invSucc p) k * mq (gvK (cxM v) (p + 1))) * R.ofQ (mq 4)) := by
  have h0 : Q.Le 0 (mq (fact k) * liPq (invSucc p) k) := Q.mul_nonneg (ofInt_nonneg _) (ls_pq_nonneg (invSucc_nonneg p) k)
  refine HInt_le (momF_locuc v k) (momF_rdecay v k) (R.ofQ_le (Q.mul_nonneg h0 (ofInt_nonneg _))) fun n u hu => ?_
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hw := Gv_wdecay (norm_le_cxM v) (p + 1) hu
  refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv_of_le
    (R.abs_of_nonneg (R.pw_nonneg hu0 k)) (lc_pw_fact p hu0 k)) (norm_nonneg _)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ (mq (p + 1)) * u), norm (GV v u)]
    (e1 := .mul (.mul (.const (mq (fact k) * liPq (invSucc p) k)) (.var 0)) (.var 1))
    (e2 := .mul (.const (mq (fact k) * liPq (invSucc p) k)) (.mul (.var 0) (.var 1))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le h0) hw) (R.le_of_eqv ?_))
  exact RE.eqv [r2 n] (e1 := .mul (.const (mq (fact k) * liPq (invSucc p) k)) (.mul (.const (mq (gvK (cxM v) (p + 1))))
    (.var 0))) (e2 := .mul (.const (mq (fact k) * liPq (invSucc p) k * mq (gvK (cxM v) (p + 1)))) (.var 0))
    fun v => by qrc

theorem lc_re_le (z : Cx) : R.Le (R.abs z.re) (norm z) :=
  R.le_trans (R.le_of_eqv (RE.eqv [R.abs z.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
    (R.add_le_add (R.le_refl _) (R.abs_nonneg _))

theorem lc_sg_abs (k : Nat) (x : R) : R.Eqv (R.abs (liSg k x)) (R.abs x) := by
  unfold liSg; split
  · exact R.eqv_refl _
  · exact R.abs_neg_eqv _

/-! ## The coefficients of ξ -/

/-- `β = 1/(2(p+1))`. -/
abbrev lcB (p : Nat) : Q := invSucc p * invSucc 1

/-- `G_p = 4(K_H + K_0)`. -/
abbrev lcG (p : Nat) : Q := mq (4 * (gvK (cxM hf) (p + 1) + gvK (cxM (ofR (R.ofQ 0))) (p + 1)))

/-- **`|L_k| ≤ G_p βᵏ`.** -/
theorem lc_xiL_bd (p k : Nat) : R.Le (R.abs (xiL k)) (R.ofQ (lcG p * liPq (lcB p) k)) := by
  have hH := R.le_trans (lc_re_le _) (lc_mom_bd hf p k)
  have h0 := R.le_trans (lc_re_le _) (lc_mom_bd (ofR (R.ofQ 0)) p k)
  have hD : Q.Le 0 (⟨1, liD k, liD_pos k⟩ : Q) := by
    unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega
  have hs : R.Le (R.abs (liMomH k + liSg k (liMom0 k)))
      (R.ofQ (mq (fact k) * liPq (invSucc p) k * mq (gvK (cxM hf) (p + 1))) * R.ofQ (mq 4) +
        R.ofQ (mq (fact k) * liPq (invSucc p) k * mq (gvK (cxM (ofR (R.ofQ 0))) (p + 1))) * R.ofQ (mq 4)) :=
    R.le_trans (R.abs_add_le _ _) (R.add_le_add hH (R.le_of_eqv_of_le (lc_sg_abs k _) h0))
  refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _)
    (R.abs_of_nonneg (R.ofQ_le hD)))) (R.le_trans (R.mul_le_mul_nonneg hs (R.ofQ_le hD)) (R.le_of_eqv ?_))
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (lx_liD k))) ?_
  -- regroup so that `k!·(1/k!)` and the two powers meet
  refine R.eqv_trans (RE.eqv [] (e1 := .mul (.add (.mul (.const (mq (fact k) * liPq (invSucc p) k * mq (gvK (cxM hf) (p + 1))))
      (.const (mq 4))) (.mul (.const (mq (fact k) * liPq (invSucc p) k * mq (gvK (cxM (ofR (R.ofQ 0))) (p + 1))))
        (.const (mq 4)))) (.const (tm (mq 1) k * liPq (invSucc 1) k)))
    (e2 := .mul (.const (mq (fact k) * tm (mq 1) k)) (.mul (.const (mq (4 * (gvK (cxM hf) (p + 1) + gvK (cxM (ofR (R.ofQ 0))) (p + 1)))))
      (.const (liPq (invSucc p) k * liPq (invSucc 1) k))))
    fun v => ?_) ?_
  · simp only [RE.ev]; generalize mq (fact k) = F; generalize liPq (invSucc p) k = P
    generalize tm (mq 1) k = T; generalize liPq (invSucc 1) k = H
    generalize gvK (cxM hf) (p + 1) = a; generalize gvK (cxM (ofR (R.ofQ 0))) (p + 1) = b
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
    push_cast; iring
  · refine R.eqv_trans (R.mul_respects (R.ofQ_eqv (tm_fact k)) (R.mul_respects (R.eqv_refl _)
      (R.ofQ_eqv (lc_pq_mul _ _ k)))) ?_
    exact RE.eqv [] (e1 := .mul (.const 1) (.mul (.const (lcG p)) (.const (liPq (lcB p) k))))
      (e2 := .const (lcG p * liPq (lcB p) k)) fun v => by qrc

/-- `A_p = 4(p+1)²·G_p`. -/
abbrev lcA (p : Nat) : Q := lcG p * mq (4 * (p + 1) * (p + 1))

theorem lc_A_nonneg (p : Nat) : Q.Le 0 (lcA p) := Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)

theorem lc_B_nonneg (p : Nat) : Q.Le 0 (lcB p) := Q.mul_nonneg (invSucc_nonneg p) (invSucc_nonneg 1)

/-- **`|a_{i+1}| ≤ A_p β^{i+1}`**: the Taylor coefficients of `ξ` at `s = 1` decay faster than any geometric
sequence, with explicit constants. -/
theorem lc_xiA_bd (p : Nat) : ∀ i, R.Le (R.abs (xiA (i + 1))) (R.ofQ (lcA p * liPq (lcB p) (i + 1)))
  | 0 => by
    show R.Le (R.abs (xiL 0 * R.ofQ (invSucc 1))) _
    refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _)
      (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))))) (R.le_trans (R.mul_le_mul_nonneg (lc_xiL_bd p 0)
        (R.ofQ_le (invSucc_nonneg 1))) ?_)
    -- G·½ ≤ G·2(p+1) = A·β
    have hG : Q.Le 0 (lcG p) := ofInt_nonneg _
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (lcG p * 1)) (.const (invSucc 1)))
      (e2 := .mul (.const (lcG p)) (.const (invSucc 1))) fun v => by qrc)) (R.le_trans (R.mul_le_mul_left'
        (R.ofQ_le hG) (R.ofQ_le (q := mq (2 * (p + 1))) ?_)) (R.le_of_eqv ?_))
    · unfold Q.Le invSucc mq ofInt; simp only; push_cast; omega
    · refine RE.eqv [] (e1 := .mul (.const (lcG p)) (.const (mq (2 * (p + 1)))))
        (e2 := .const (lcA p * liPq (lcB p) (0 + 1))) fun v => ?_
      simp only [RE.ev]; show Q.Eqv (lcG p * mq (2 * (p + 1))) (lcG p * mq (4 * (p + 1) * (p + 1)) * (1 * (invSucc p * invSucc 1)))
      generalize lcG p = G
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring
  | j + 1 => by
    show R.Le (R.abs ((xiL (j + 1) + xiL j) * R.ofQ (invSucc 1))) _
    have hb0 := lc_B_nonneg p
    have hP := ls_pq_nonneg hb0 j
    have hG : Q.Le 0 (lcG p) := ofInt_nonneg _
    -- β^{j+1} ≤ β^j
    have hstep : R.Le (R.ofQ (lcG p * liPq (lcB p) (j + 1))) (R.ofQ (lcG p * liPq (lcB p) j)) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (lcG p * liPq (lcB p) (j + 1)))
        (e2 := .mul (.const (lcG p * liPq (lcB p) j)) (.const (lcB p))) fun v => by
          simp only [RE.ev]; show Q.Eqv (lcG p * (liPq (lcB p) j * lcB p)) _
          unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring))
        (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg hG hP)) (R.ofQ_le (q := 1) (by
          unfold Q.Le lcB invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; omega)))
          (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (lcG p * liPq (lcB p) j)) (.const 1))
            (e2 := .const (lcG p * liPq (lcB p) j)) fun v => by qrc)))
    refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _)
      (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))))) (R.le_trans (R.mul_le_mul_nonneg
        (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (lc_xiL_bd p (j + 1)) hstep) (lc_xiL_bd p j)))
        (R.ofQ_le (invSucc_nonneg 1))) (R.le_of_eqv ?_))
    refine RE.eqv [] (e1 := .mul (.add (.const (lcG p * liPq (lcB p) j)) (.const (lcG p * liPq (lcB p) j))) (.const (invSucc 1)))
      (e2 := .const (lcA p * liPq (lcB p) (j + 1 + 1))) fun v => ?_
    simp only [RE.ev]
    show Q.Eqv _ (lcG p * mq (4 * (p + 1) * (p + 1)) * (liPq (lcB p) j * (invSucc p * invSucc 1) * (invSucc p * invSucc 1)))
    generalize lcG p = G; generalize liPq (lcB p) j = P
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring

/-! ## The binomial theorem -/

theorem lc_bin_cast (K j : Nat) :
    R.Eqv (R.ofQ (mq (bin (K + 1) (j + 1)))) (R.ofQ (mq (bin K j)) + R.ofQ (mq (bin K (j + 1)))) := by
  show R.Eqv (R.ofQ (mq (bin K j + bin K (j + 1)))) _
  refine RE.eqv [] (e1 := .const (mq (bin K j + bin K (j + 1)))) (e2 := .add (.const (mq (bin K j))) (.const (mq (bin K (j + 1)))))
    fun v => ?_
  simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, Int.natCast_add]; push_cast; iring

/-- **The binomial theorem**: `Σ_{j ≤ K} C(K, j) xʲ = (1 + x)^K`. -/
theorem lc_binom (x : R) : ∀ K, R.Eqv (liSum (fun j => R.ofQ (mq (bin K j)) * R.pw x j) (K + 1))
    (R.pw (R.ofQ 1 + x) K)
  | 0 => RE.eqv [] (e1 := .add (.const 0) (.mul (.const (mq 1)) (.const 1))) (e2 := .const 1) fun v => by
      simp only [RE.ev]; decide
  | K + 1 => by
    have ih := lc_binom x K
    -- S(K+1) = 1 + Σ_{j ≤ K} (C(K,j) + C(K,j+1)) x^{j+1} = x·S(K) + S(K) + C(K,K+1)x^{K+1}
    refine R.eqv_trans (liSum_first _ (K + 1)) ?_
    have e1 : R.Eqv (liSum (fun j => R.ofQ (mq (bin (K + 1) (j + 1))) * R.pw x (j + 1)) (K + 1))
        (liSum (fun j => R.ofQ (mq (bin K j)) * R.pw x j) (K + 1) * x +
          liSum (fun j => R.ofQ (mq (bin K (j + 1))) * R.pw x (j + 1)) (K + 1)) := by
      refine R.eqv_trans (liSum_congrE _ fun j _ => ?_) (R.eqv_trans (liSum_addE _ _ _) (R.add_respects
        (liSum_mulR _ _ _) (R.eqv_refl _)))
      refine R.eqv_trans (R.mul_respects (lc_bin_cast K j) (R.eqv_refl _)) ?_
      show R.Eqv _ (R.ofQ (mq (bin K j)) * R.pw x j * x + R.ofQ (mq (bin K (j + 1))) * (R.pw x j * x))
      exact RE.eqv [R.ofQ (mq (bin K j)), R.ofQ (mq (bin K (j + 1))), R.pw x j, x]
        (e1 := .mul (.add (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
        (e2 := .add (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.mul (.var 1) (.mul (.var 2) (.var 3)))) fun v => by qring
    -- 1 + Σ_{j ≤ K} C(K,j+1) x^{j+1} = S(K) + C(K,K+1) x^{K+1} = S(K)
    have e2 : R.Eqv (R.ofQ (mq (bin (K + 1) 0)) * R.pw x 0 + liSum (fun j => R.ofQ (mq (bin K (j + 1))) * R.pw x (j + 1)) (K + 1))
        (liSum (fun j => R.ofQ (mq (bin K j)) * R.pw x j) (K + 1)) := by
      have f := liSum_first (fun j => R.ofQ (mq (bin K j)) * R.pw x j) (K + 1)
      show R.Eqv _ (liSum (fun j => R.ofQ (mq (bin K j)) * R.pw x j) (K + 1))
      have hz : bin K (K + 1) = 0 := bin_lt K (K + 1) (Nat.lt_succ_self K)
      have g : R.Eqv (liSum (fun j => R.ofQ (mq (bin K j)) * R.pw x j) (K + 1 + 1))
          (liSum (fun j => R.ofQ (mq (bin K j)) * R.pw x j) (K + 1)) := by
        show R.Eqv (liSum _ (K + 1) + R.ofQ (mq (bin K (K + 1))) * R.pw x (K + 1)) _
        rw [hz]
        exact RE.eqv [liSum (fun j => R.ofQ (mq (bin K j)) * R.pw x j) (K + 1), R.pw x (K + 1)]
          (e1 := .add (.var 0) (.mul (.const (mq 0)) (.var 1))) (e2 := .var 0) fun v => by qrc
      refine R.eqv_trans ?_ (R.eqv_trans (R.eqv_symm f) g)
      rw [bin_zero_right, bin_zero_right]
      exact R.eqv_refl _
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) e1) ?_
    refine R.eqv_trans (RE.eqv [R.ofQ (mq (bin (K + 1) 0)) * R.pw x 0, liSum (fun j => R.ofQ (mq (bin K j)) * R.pw x j) (K + 1) * x,
        liSum (fun j => R.ofQ (mq (bin K (j + 1))) * R.pw x (j + 1)) (K + 1)]
      (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.var 1) (.add (.var 0) (.var 2))) fun v => by qring) ?_
    refine R.eqv_trans (R.add_respects (R.mul_respects ih (R.eqv_refl _)) (R.eqv_trans e2 ih)) ?_
    show R.Eqv _ (R.pw (R.ofQ 1 + x) K * (R.ofQ 1 + x))
    exact RE.eqv [R.pw (R.ofQ 1 + x) K, x] (e1 := .add (.mul (.var 0) (.var 1)) (.var 0))
      (e2 := .mul (.var 0) (.add (.const 1) (.var 1))) fun v => by qrc

/-! ## The coefficients of φ -/

/-- **`|c_{k+1}| ≤ A_p β (1+β)ᵏ`.** -/
theorem lc_cPhi_bd (p k : Nat) :
    R.Le (R.abs (cPhi (k + 1))) (R.ofQ (lcA p * lcB p) * R.pw (R.ofQ 1 + R.ofQ (lcB p)) k) := by
  show R.Le (R.abs (liSum (fun j => R.ofQ (mq (bin k j)) * xiA (j + 1)) (k + 1))) _
  refine R.le_trans (lv_sum_le (k + 1) (g := fun j => R.ofQ (lcA p * lcB p) * (R.ofQ (mq (bin k j)) * R.pw (R.ofQ (lcB p)) j))
    fun j _ => ?_) (R.le_of_eqv (R.eqv_trans (liSum_mulE _ _ _) (R.mul_respects (R.eqv_refl _) (lc_binom _ k))))
  refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg
    (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _))) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (lc_xiA_bd p j)) (R.le_of_eqv ?_))
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (Q.mul_respects (Q.eqv_refl _)
    (Q.eqv_refl (liPq (lcB p) j * lcB p))))) ?_
  refine R.eqv_trans (RE.eqv [] (e1 := .mul (.const (mq (bin k j))) (.const (lcA p * (liPq (lcB p) j * lcB p))))
    (e2 := .mul (.const (lcA p * lcB p)) (.mul (.const (mq (bin k j))) (.const (liPq (lcB p) j)))) fun v => by
      simp only [RE.ev]; generalize lcA p = A; generalize lcB p = B; generalize liPq B j = P
      unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring) ?_
  exact R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (li_pw_ofQ _ j)))

end Cx

end TDLean.Constructive
