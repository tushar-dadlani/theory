/-
  TDLean.Constructive.CxPolyLine2 -- **W335: EF10d, Landau's bound on the chosen line**.

  `Cx.poly_line` picks, by the pigeonhole, a height `y` at distance `≥ δ` from the near roots and proves
  `(ρ²)^B|p(x)|² ≥ (δ²)^B m₀·½(e^{−C}/4)²` on the line `Im x = y`. On the same line (`Cx.poly_line2`):
  **`R_s·‖Σ_{roots} 1/(x − a)‖ ≤ R_s·B·2(k_δ+1) + 4(λ₀+2)(n_θ+1)² + R_s·n·2(k+1)·q^K·2(m+1)`** (`Cx.poly_logd`): the
  near roots are `1/(k_δ+1)` away (pigeonhole), the far roots far (`Cx.far_dsq_bd`: `|x − a| = |a|·|1 − x/a|`).
  The same height carries the lower bound and the log-derivative bound.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPolyLogd

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem far_inv_alg (x a b : Cx) : Eqv (-(a * (ofR (R.ofQ 1) + -(x * b)))) (x * (a * b) + -a) :=
  ⟨RE.eqv [x.re, x.im, a.re, a.im, b.re, b.im]
      (e1 := .neg (.add (.mul (.var 2) (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
        (.neg (.mul (.var 3) (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))))))
      (e2 := .add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
        (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.neg (.var 2))) fun v => by qrpr,
    RE.eqv [x.re, x.im, a.re, a.im, b.re, b.im]
      (e1 := .neg (.add (.mul (.var 2) (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
        (.mul (.var 3) (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))))
      (e2 := .add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
        (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.neg (.var 3))) fun v => by qrpr⟩

/-- A far root is far from `x`: `m²|x − a|² ≥ 1` from `|a|² ≥ c`, `|x/a| ≤ q`. -/
theorem far_dsq_bd {x a : Cx} (ap : Apart0 a) {q c : Q} {mq_ mw : Nat} (hqQ : Q.Le q (1 + -invSucc mq_))
    (hxb : R.Le (norm (x * inv a ap)) (R.ofQ q)) (hfar : R.Le (R.ofQ c) (normSq a))
    (hmwc : Q.Le (invSucc 0) (mq (mw * mw) * (c * (invSucc mq_ * invSucc mq_)))) :
    R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (mw * mw)) * dsq 0 0 (x + -a)) := by
  have hf : R.Le (R.ofQ (invSucc mq_)) (R.abs ((x * inv a ap).re + -R.ofQ 1)) :=
    farHi hqQ (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) hxb))
  have hf' : R.Le (R.ofQ (invSucc mq_)) (R.abs (ofR (R.ofQ 1) + -(x * inv a ap)).re) :=
    R.le_trans hf (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_neg_eqv _)) (R.abs_respects (RE.eqv [(x * inv a ap).re]
      (e1 := .neg (.add (.var 0) (.neg (.const 1)))) (e2 := .add (.const 1) (.neg (.var 0))) fun v => by qrpr))))
  have hsq : R.Le (R.ofQ (invSucc mq_) * R.ofQ (invSucc mq_)) (normSq (ofR (R.ofQ 1) + -(x * inv a ap))) :=
    R.le_trans (sq_le_of_abs (R.ofQ_le (invSucc_nonneg _)) hf') (re_sq_le _)
  have ex : Eqv (x + -a) (-(a * (ofR (R.ofQ 1) + -(x * inv a ap)))) :=
    eqv_symm (eqv_trans (far_inv_alg _ _ _) (add_respects (eqv_trans (mul_respects (eqv_refl x) (mul_inv a ap))
      (bc_m1 x)) (eqv_refl _)))
  have hns : R.Eqv (dsq 0 0 (x + -a)) (normSq a * normSq (ofR (R.ofQ 1) + -(x * inv a ap))) :=
    R.eqv_trans (R.eqv_symm (dsq0_alg _)) (R.eqv_trans (normSq_respects ex) (R.eqv_trans (normSq_neg _) (normSq_mul _ _)))
  have hb := rmul_le2 hfar hsq (normSq_nonneg a) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))
  refine R.le_trans (R.ofQ_le hmwc) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (mq (mw * mw) * (c * (invSucc mq_ * invSucc mq_))))
    (e2 := .mul (.const (mq (mw * mw))) (.mul (.const c) (.mul (.const (invSucc mq_)) (.const (invSucc mq_)))))
    fun v => Q.eqv_refl _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_le_of_eqv hb (R.eqv_symm hns))))

set_option maxHeartbeats 1000000 in
/-- **The line of `Cx.poly_line` also carries Landau's bound for `p′/p`.** -/
theorem poly_line2 {p : List Cx} {n m K nθ mq_ k N B S N2 : Nat} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) (hM : n + 1 ≤ 2 ^ m)
    {τ R1 ρn Rs q θ c m0 y0 : Q} (hR1 : 0 < R1.num) (hρn : 0 < ρn.num) (hρR : R.Le (R.ofQ ρn) (R.ofQ R1))
    (hg : 0 < ((R1 + -ρn) * (R1 + -ρn)).num) (hg1 : R.Le (R.ofQ ((R1 + -ρn) * (R1 + -ρn))) (R.ofQ 1))
    (hρ1 : R.Le (R.ofQ 1) (R.ofQ ρn * R.ofQ ρn))
    (hτ : R.Le (R.ofQ τ + R.ofQ (invSucc N)) (R.ofQ ρn * R.ofQ ρn)) (hτc : R.Le (R.ofQ c) (R.ofQ τ + -R.ofQ (invSucc N)))
    (hRs0 : Q.Le 0 Rs) (hRsR : R.Le (R.ofQ Rs * R.ofQ Rs) (R.ofQ R1 * R.ofQ R1))
    (hc : 0 < c.num) (hq : 0 < q.num) (hck : R.Le (R.ofQ (invSucc k)) (R.ofQ c)) (hm0p : 0 < m0.num)
    {Mb : R} (hMb0 : R.Le (R.ofQ 0) Mb) (hMb : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ R1) * pow (ωm m) j))) Mb)
    (hm0 : R.Le (R.ofQ m0) (normSq (peval p (ofR (R.ofQ 0)))))
    (hB : R.Lt (R.pw (R.ofQ ρn * R.ofQ ρn) (B + 1) * (R.pw (R.ofQ R1 * R.ofQ R1) (B + 1) * Mb))
      (R.pw (R.ofQ R1 * R.ofQ R1 * (R.ofQ R1 * R.ofQ R1)) (B + 1) * R.ofQ m0))
    (hq0 : Q.Le 0 q) (hqm : R.Le (R.ofQ q + R.ofQ (invSucc mq_)) (R.ofQ 1))
    (hε : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) n + -R.ofQ 1) (R.ofQ (invSucc 1)))
    (hK : 2 * K < 2 ^ m) (hθ0 : Q.Le 0 θ) (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc nθ)) (R.ofQ 1))
    (hus : R.Le (R.ofQ (mq 2) * (R.ofQ Rs * R.ofQ Rs)) (R.ofQ q * R.ofQ q * R.ofQ c))
    {lam0 : R} (hl0 : R.Le (R.ofQ 0) lam0)
    (hlam : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρn * R.ofQ ρn) B * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * Mb)))
      (R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) B * m0) * (R.exp lam0 * R.exp lam0)))
    (hδ0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1 * invSucc S) + -R.ofQ (invSucc N2)))
    (hδ1 : R.Le ((R.ofQ (invSucc 1 * invSucc S) + -R.ofQ (invSucc N2)) * (R.ofQ (invSucc 1 * invSucc S) + -R.ofQ (invSucc N2)))
      (R.ofQ 1))
    {mw kd : Nat} (hmw : 2 * kd + 2 ≤ mw)
    (hkd : R.Le (R.ofQ (invSucc kd)) (R.ofQ (invSucc 1 * invSucc S) + -R.ofQ (invSucc N2)))
    (hqQ : Q.Le q (1 + -invSucc mq_)) (hmwc : Q.Le (invSucc 0) (mq (mw * mw) * (c * (invSucc mq_ * invSucc mq_)))) :
    ∃ i, i ≤ B ∧ ∀ x : Cx, R.Eqv x.im (R.ofQ (y0 + mq i * invSucc S)) → R.Le (norm x) (R.ofQ θ * R.ofQ Rs) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q * R.ofQ q * R.ofQ c) →
      (      R.Le (R.pw ((R.ofQ (invSucc 1 * invSucc S) + -R.ofQ (invSucc N2)) * (R.ofQ (invSucc 1 * invSucc S) + -R.ofQ (invSucc N2))) B *
          (R.ofQ m0 * (R.ofQ (invSucc 1) *
          ((R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1))))) *
           (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1)))))))))
        (R.pw (R.ofQ ρn * R.ofQ ρn) B * normSq (peval p x))) ∧
      R.Le (R.ofQ Rs * norm (wsumL (pfactor n p hlen hlead).1 mw x))
        (R.ofQ Rs * R.ofQ (mq (B * (2 * (kd + 1)))) +
          ((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * (R.ofQ (mq (nθ + 1)) * R.ofQ (mq (nθ + 1))) +
            R.ofQ Rs * (R.ofQ (mq n) * (R.ofQ (mq (2 * (k + 1))) * (R.pw (R.ofQ q) K * R.ofQ (mq (2 * (mq_ + 1)))))))) ∧
      ∀ z, z ∈ (pfactor n p hlen hlead).1 → R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (mw * mw)) * dsq 0 0 (x + -z)) := by
  have hz := (pfactor n p hlen hlead).2.1
  have hp : ∀ x, Eqv (peval p x) (prodLin ((pfactor n p hlen hlead).1.filter (nearB N τ)) x *
      prodLin ((pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a)) x) := fun x =>
    eqv_trans ((pfactor n p hlen hlead).2.2 x) (prodLin_filter _ x _)
  have hnear : ∀ a, a ∈ (pfactor n p hlen hlead).1.filter (nearB N τ) → R.Le (normSq a) (R.ofQ ρn * R.ofQ ρn) :=
    fun a ha => near_bd hτ (mem_of_mem_filter ha).2
  have hfar : ∀ a, a ∈ (pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a) → R.Le (R.ofQ c) (normSq a) :=
    fun a ha => far_bd hτc (mem_of_mem_filter ha).2
  have hcount := jensen_circ_count hlen hlead hM hMb0 hMb (R.mul_self_nonneg _) hm0 hB List.filter_sublist hnear
  have hL'len : ((pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a)).length ≤ n := by
    have := filter_len_le (fun a => !nearB N τ a) (pfactor n p hlen hlead).1; omega
  obtain ⟨i, hi, hpig⟩ := height_pigeon (B := B) (S := S) (N := N2) y0 _ hcount
  refine ⟨i, hi, fun x hxim hx hxs => ?_⟩
  have ewf := wsumL_filter (nearB N τ) mw x (pfactor n p hlen hlead).1
  generalize hLd : (pfactor n p hlen hlead).1.filter (nearB N τ) = L at *
  generalize hL'd : (pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a) = L' at *
  obtain ⟨d, hd⟩ : ∃ d, B = L.length + d := ⟨B - L.length, by omega⟩
  have hρ0 : R.Le (R.ofQ 0) (R.ofQ ρn * R.ofQ ρn) := R.mul_self_nonneg _
  have hgq0 : R.Le (R.ofQ 0) (R.ofQ ((R1 + -ρn) * (R1 + -ρn))) := R.ofQ_le (qle_of_pos hg)
  -- the `|L|`-version of `hlam`
  have hlamL : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * Mb)))
      (R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length * m0) * (R.exp lam0 * R.exp lam0)) := by
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_nonneg
      (R.le_trans (R.pw_mono_exp hρ1 L.length d) (R.le_of_eqv (by rw [hd]; exact R.eqv_refl _)))
      (R.mul_nonneg (R.mul_self_nonneg _) hMb0))) (R.le_trans hlam (R.mul_le_mul_nonneg ?_
        (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _))))
    refine R.le_of_eqv_of_le (R.eqv_symm (ofQ_mulE _ _)) (R.le_of_le_of_eqv (R.mul_le_mul_nonneg ?_
      (R.ofQ_le (qle_of_pos hm0p))) (ofQ_mulE _ _))
    refine R.le_of_eqv_of_le (R.eqv_symm (pw_ofQc _ _)) (R.le_of_le_of_eqv ?_ (pw_ofQc _ _))
    rw [hd]; exact R.pw_anti hgq0 hg1 L.length d
  have hδ : ∀ a, a ∈ L → R.Le ((R.ofQ (invSucc 1 * invSucc S) + -R.ofQ (invSucc N2)) *
      (R.ofQ (invSucc 1 * invSucc S) + -R.ofQ (invSucc N2))) (normSq (x + -a)) := fun a ha => by
    refine R.le_trans (sq_le_of_abs hδ0 (R.le_trans (hpig a ha) (R.le_of_eqv ?_))) (im_sq_le _)
    exact R.eqv_trans (R.eqv_symm (R.abs_neg_eqv _)) (R.abs_respects (R.eqv_trans (RE.eqv [a.im, R.ofQ (y0 + mq i * invSucc S)]
      (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc)
      (R.add_respects (R.eqv_symm hxim) (R.eqv_refl _))))
  have hε' : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) L'.length + -R.ofQ 1) (R.ofQ (invSucc 1)) := by
    have hε0 : R.Le (R.ofQ 1) (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) :=
      R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) fun v => by first | qr2 | qrh2 | qringc)
        (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.add_nonneg (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _))
          (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _)))))
    obtain ⟨e, he⟩ : ∃ e, n = L'.length + e := ⟨n - L'.length, by omega⟩
    refine R.le_trans (R.add_le_add (R.pw_mono_exp hε0 L'.length e) (R.le_refl _)) ?_
    rw [← he]; exact hε
  have hk' : ∀ a, a ∈ L' → R.Le (R.ofQ (invSucc k)) (normSq a) := fun a ha => R.le_trans hck (hfar a ha)
  have hnd : ∀ a, a ∈ L → R.Le (R.ofQ (invSucc kd)) (norm (x + -a)) := fun a ha =>
    R.le_trans hkd (R.le_trans (hpig a ha) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_neg_eqv _))
      (R.abs_respects (R.eqv_trans (RE.eqv [a.im, R.ofQ (y0 + mq i * invSucc S)]
        (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc)
        (R.add_respects (R.eqv_symm hxim) (R.eqv_refl _)))))) (abs_im_le _)))
  have hmF : ∀ a, a ∈ L' → R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (mw * mw)) * dsq 0 0 (x + -a)) := fun a ha =>
    far_dsq_bd (apart_of_normSq (hk' a ha)) hqQ (norm_div_le _ hc hq (hfar a ha) hxs) (hfar a ha) hmwc
  have hex : ∀ z, z ∈ (pfactor n p hlen hlead).1 →
      R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (mw * mw)) * dsq 0 0 (x + -z)) := fun z hz => by
    cases hb : nearB N τ z
    · exact hmF z (hL'd ▸ List.mem_filter.mpr ⟨hz, by simp [hb]⟩)
    · exact dsq_of_far (invSucc_nonneg kd) (hnd z (hLd ▸ List.mem_filter.mpr ⟨hz, hb⟩)) (hmG_mono hmw)
  refine ⟨?_, ?_, hex⟩
  rotate_left
  ·
    have hβ : ∀ b, b ∈ invL k L' hk' → R.Le (norm b) (R.ofQ (mq (2 * (k + 1)))) :=
      invL_forall (P := fun b => R.Le (norm b) (R.ofQ (mq (2 * (k + 1))))) L' hk' (fun a ha ap =>
        R.le_of_eqv_of_le (norm_respects (inv_resp (eqv_refl a) ap (apart_of_normSq (hk' a ha))))
          (inv_bdK (apart_of_normSq (hk' a ha)) rfl))
    have lg := poly_logd (m := m) (K := K) (nθ := nθ) (mq_ := mq_) (k := k) (by omega) hp hR1 hρn hρR hg hRs0 hRsR hc hq
      hck hm0p hnear hfar hMb0 hMb hm0 hq0 hqm hε' hK hθ0 hθ hus hl0 hlamL hk' hx hxs hmw hnd hmF hqQ
      (R.ofQ_le (ofInt_nonneg _)) hβ
    have hLB : L.length ≤ B := by omega
    refine R.le_trans (R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (norm_respects ewf)) lg) ?_
    exact R.add_le_add (R.mul_le_mul_left' (R.ofQ_le hRs0) (mq_cast_le (Nat.mul_le_mul_right _ hLB)))
      (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le hRs0) (R.mul_le_mul_nonneg (mq_cast_le hL'len)
        (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.pw_nonneg (R.ofQ_le hq0) K)
          (R.ofQ_le (ofInt_nonneg _)))))))
  ·
    have pl := poly_low (m := m) (K := K) (nθ := nθ) (mq_ := mq_) (k := k) (by omega) hp hR1 hρn hρR hg hRs0 hRsR hc hq hck
      hm0p hnear hfar hMb0 hMb hm0 hq0 hqm hε' hK hθ0 hθ hus hl0 hlamL hx hxs (prodLin_circ_low (R.mul_self_nonneg _) L hδ)
    have hK0 : R.Le (R.ofQ 0) (R.ofQ m0 * (R.ofQ (invSucc 1) *
        ((R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1))))) *
         (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1)))))))) :=
      R.mul_nonneg (R.ofQ_le (qle_of_pos hm0p)) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1))
        (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.exp_nonneg _))
          (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.exp_nonneg _))))
    rw [hd]
    exact R.le_trans (R.mul_le_mul_nonneg (R.pw_anti (R.mul_self_nonneg _) hδ1 L.length d) hK0)
      (R.le_trans pl (R.mul_le_mul_nonneg (R.pw_mono_exp hρ1 L.length d) (normSq_nn _)))

end Cx

end TDLean.Constructive
