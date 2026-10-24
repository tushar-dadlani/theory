/-
  TDLean.Constructive.CxPolyLogd -- **W334: EF10c, Landau's lemma for a monic polynomial**.

  Split the roots of a monic `p` into near (`|a| ≤ ρ`) and far (`|a|² ≥ c`) as in `Cx.poly_low`. Then at a point `x`
  near `0`:
  * the near part `Σ_{near} 1/(x − a)` is at most `|L|·2(k+1)` when every near root is `1/(k+1)` away from `x`
    (`Cx.near_logd`);
  * the far part equals the far sum of W333 (`Cx.far_eq`, `Cx.wsum_fLk`: `1/(x − a) = b·kern₁(xb)`, `b = 1/a`), and
    its Borel–Carathéodory samples are bounded exactly as in `Cx.poly_low` (`Cx.far_samples`, the bound `e^{λ₀}` on
    the circle `R_s` from `|p| ≤ M` on the circle `R₁` and the maximum principle);
  * **`Cx.poly_logd`**: `R_s·‖Σ_{all roots} 1/(x − a)‖ ≤ R_s·|L|·2(k+1) + 4(λ₀+2)(n_θ+1)² + R_s·|L′|·β·q^K·2(m+1)`.
  This is Landau's lemma `p′/p = Σ_{near} 1/(x − a) + O(λ₀/R_s)` with every constant explicit.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFarLogd
import TDLean.Constructive.CxPolyLine

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option maxHeartbeats 1000000 in
/-- **The far factor's samples**, the part of `Cx.poly_low` before Borel–Carathéodory. -/
theorem far_samples {p : List Cx} {m K nθ mq_ k : Nat} {L L' : List Cx}
    (hL' : L'.length + 1 ≤ 2 ^ m) (hp : ∀ x, Eqv (peval p x) (prodLin L x * prodLin L' x))
    {R1 ρn Rs q θ c m0 : Q} (hR1 : 0 < R1.num) (hρn : 0 < ρn.num) (hρR : R.Le (R.ofQ ρn) (R.ofQ R1))
    (hg : 0 < ((R1 + -ρn) * (R1 + -ρn)).num) (hRs0 : Q.Le 0 Rs) (hRsR : R.Le (R.ofQ Rs * R.ofQ Rs) (R.ofQ R1 * R.ofQ R1))
    (hc : 0 < c.num) (hq : 0 < q.num) (hck : R.Le (R.ofQ (invSucc k)) (R.ofQ c)) (hm0p : 0 < m0.num)
    (hnear : ∀ a, a ∈ L → R.Le (normSq a) (R.ofQ ρn * R.ofQ ρn)) (hfar : ∀ a, a ∈ L' → R.Le (R.ofQ c) (normSq a))
    {Mb : R} (hMb0 : R.Le (R.ofQ 0) Mb) (hMb : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ R1) * pow (ωm m) j))) Mb)
    (hm0 : R.Le (R.ofQ m0) (normSq (peval p (ofR (R.ofQ 0)))))
    (hq0 : Q.Le 0 q) (hqm : R.Le (R.ofQ q + R.ofQ (invSucc mq_)) (R.ofQ 1))
    (hε : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) L'.length + -R.ofQ 1) (R.ofQ (invSucc 1)))
    (hK : 2 * K < 2 ^ m) (hθ0 : Q.Le 0 θ) (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc nθ)) (R.ofQ 1))
    (hus : R.Le (R.ofQ (mq 2) * (R.ofQ Rs * R.ofQ Rs)) (R.ofQ q * R.ofQ q * R.ofQ c))
    {lam0 : R} (hl0 : R.Le (R.ofQ 0) lam0)
    (hlam : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * Mb)))
      (R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length * m0) * (R.exp lam0 * R.exp lam0)))
    (hk' : ∀ a, a ∈ L' → R.Le (R.ofQ (invSucc k)) (normSq a)) :
    ∀ j, j < 2 ^ m → R.Le (norm (prodL (invL k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))) (R.exp lam0) := by
  have hgp := qpw_posN hg L.length
  have hG0 : R.Le (R.ofQ 0) (R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length)) := R.ofQ_le (qle_of_pos hgp)
  have hρ2 : R.Le (R.ofQ 0) (R.ofQ ρn * R.ofQ ρn) := R.mul_self_nonneg _
  -- `G |f(w_i)|² ≤ M_b` on the circle `R₁`, `G = ((R₁ − ρ)²)^{|L|}`, `f` the far factor
  have hGf : ∀ i, i < 2 ^ m → R.Le (R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length) *
      normSq (prodLin L' (ofR (R.ofQ R1) * pow (ωm m) i))) Mb := fun i hi => by
    have hw := ns_ωpt m (R.ofQ R1) i
    have hlow := prodLin_circ_low (R.mul_self_nonneg (R.ofQ R1 + -R.ofQ ρn)) L (fun a ha =>
      dist_circ_in hρn hR1 hρR hw (hnear a ha))
    exact R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (R.pw_respects (ofQ_sub_sq _ _) _)
      (pw_ofQc _ _))) hlow) (normSq_nn _)) (R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (normSq_respects (hp _))
        (normSq_mul _ _))) (hMb i hi))
  -- the scaled far factor `G f` has `|G f(w_i)|² ≤ G M_b`
  have hY : ∀ i, i < 2 ^ m → R.Le (normSq (peval (pscale (ofR (R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length))) (plin L'))
      (ofR (R.ofQ R1) * pow (ωm m) i))) (R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length) * Mb) := fun i hi => by
    refine R.le_of_eqv_of_le (R.eqv_trans (normSq_respects (eqv_trans (peval_pscale _ _ _) (mul_respects (eqv_refl _)
      (peval_plin L' _)))) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (jc_nsofR _) (R.eqv_refl _))))
      (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length),
        normSq (prodLin L' (ofR (R.ofQ R1) * pow (ωm m) i))]
        (e1 := .mul (.mul (.var 0) (.var 0)) (.var 1)) (e2 := .mul (.var 0) (.mul (.var 0) (.var 1))) fun v => by qringc))
        (R.mul_le_mul_left' hG0 (hGf i hi)))
  have hY0 := R.mul_nonneg hG0 hMb0
  have hlen' : (pscale (ofR (R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length))) (plin L')).length ≤ 2 ^ m := by
    rw [pscale_length, plin_length]; omega
  -- `|p(0)|²` against the far factor at `0`
  have h0 : R.Le (R.ofQ m0) (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * normSq (prodLin L' (ofR (R.ofQ 0)))) :=
    R.le_trans hm0 (R.le_of_eqv_of_le (R.eqv_trans (normSq_respects (hp _)) (normSq_mul _ _))
      (R.mul_le_mul_nonneg (prodLin_zero_le hρ2 L hnear) (normSq_nn _)))
  have hexp1 : R.Le (R.ofQ 1) (R.exp lam0) := R.le_trans (R.le_of_eqv (RE.eqv [lam0] (e1 := .const 1)
    (e2 := .add (.const 1) (.const 0)) fun v => by first | qr2 | qrh2 | qringc)) (R.le_trans (R.add_le_add (R.le_refl _) hl0)
      (R.one_add_le_exp hl0))
  -- the samples of the normalised far factor are at most `e^{λ₀}`
  intro j hj
  have hu : R.Le (normSq (ofR (R.ofQ Rs) * pow (ωm m) j)) (R.ofQ R1 * R.ofQ R1) :=
    R.le_of_eqv_of_le (ns_ωpt m _ j) hRsR
  have hmax := max_princ _ hlen' (R.ofQ R1) hY0 hY hu
  have hz := normSq_nn (prodL (invL k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))
  have e1 := ns_far_split hk' (ofR (R.ofQ Rs) * pow (ωm m) j)
  -- `G |f(u)|² ≤ M² M_b`
  have hGu : R.Le (R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length) * normSq (prodLin L' (ofR (R.ofQ Rs) * pow (ωm m) j)))
      (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * Mb) := by
    refine cancel_qmul hgp (R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv hmax ?_))
    · exact R.eqv_trans (RE.eqv [R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length),
        normSq (prodLin L' (ofR (R.ofQ Rs) * pow (ωm m) j))]
        (e1 := .mul (.var 0) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1)) fun v => by qringc)
        (R.eqv_symm (R.eqv_trans (normSq_respects (eqv_trans (peval_pscale _ _ _) (mul_respects (eqv_refl _)
          (peval_plin L' _)))) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (jc_nsofR _) (R.eqv_refl _)))))
    · exact RE.eqv [R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length), Mb]
        (e1 := .mul (.mul (.const (mq (2 ^ m))) (.const (mq (2 ^ m)))) (.mul (.var 0) (.var 1)))
        (e2 := .mul (.var 0) (.mul (.mul (.const (mq (2 ^ m))) (.const (mq (2 ^ m)))) (.var 1))) fun v => by qringc
  -- `G m₀ · 2|z|² ≤ G m₀ e^{2λ₀}`
  have h2 : R.Le (R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length * m0) * (R.ofQ (mq 2) *
      normSq (prodL (invL k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))))
      (R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length * m0) * (R.exp lam0 * R.exp lam0)) := by
    refine R.le_trans ?_ hlam
    have h3 := R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) hG0) (R.mul_le_mul_nonneg h0 hz)
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_of_eqv_of_le ?_ (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
      (R.mul_le_mul_left' (R.pw_nonneg hρ2 _) hGu))))
    · exact R.eqv_trans (R.mul_respects (R.eqv_symm (ofQ_mulE _ _)) (R.eqv_refl _))
        (RE.eqv [R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length), R.ofQ m0, normSq (prodL (invL k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))]
          (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (mq 2)) (.var 2)))
          (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.var 1) (.var 2))) fun v => by qringc)
    · exact R.eqv_trans (RE.eqv [R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length), R.pw (R.ofQ ρn * R.ofQ ρn) L.length,
        normSq (prodLin L' (ofR (R.ofQ 0))), normSq (prodL (invL k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))]
        (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
        (e2 := .mul (.const (mq 2)) (.mul (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 3))))) fun v => by qringc)
        (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm e1))))
  have h4 := cancel_qmul (qmul_pos hgp hm0p) h2
  exact R.le_of_sq_le_ge1 (norm_nonneg _) hexp1 (R.le_trans (norm_sq_le_two _) h4)


/-- `Σ` over a list splits along a filter. -/
theorem wsumL_filter (f : Cx → Bool) (m : Nat) (x : Cx) : ∀ zs : List Cx,
    Eqv (wsumL zs m x) (wsumL (zs.filter f) m x + wsumL (zs.filter (fun a => !f a)) m x)
  | [] => eqv_symm (bl_0add _)
  | a :: zs => by
    have ih := wsumL_filter f m x zs
    unfold List.filter
    cases f a
    · show Eqv (wkn a m x + wsumL zs m x) (wsumL (zs.filter f) m x + (wkn a m x + wsumL (zs.filter (fun a => !f a)) m x))
      exact eqv_trans (add_respects (eqv_refl _) ih) (add3_swap _ _ _)
    · show Eqv (wkn a m x + wsumL zs m x) ((wkn a m x + wsumL (zs.filter f) m x) + wsumL (zs.filter (fun a => !f a)) m x)
      exact eqv_trans (add_respects (eqv_refl _) ih) (eqv_symm (add_assoc' _ _ _))
where
  add3_swap (A B C : Cx) : Eqv (A + (B + C)) (B + (A + C)) :=
    ⟨RE.eqv [A.re, B.re, C.re] (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.var 1) (.add (.var 0) (.var 2)))
        fun v => by qrpr,
      RE.eqv [A.im, B.im, C.im] (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.var 1) (.add (.var 0) (.var 2)))
        fun v => by qrpr⟩
  add_assoc' (A B C : Cx) : Eqv ((A + B) + C) (A + (B + C)) :=
    ⟨RE.eqv [A.re, B.re, C.re] (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 1) (.var 2)))
        fun v => by qrpr,
      RE.eqv [A.im, B.im, C.im] (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 1) (.var 2)))
        fun v => by qrpr⟩

/-- **The near roots**: `‖Σ_{a ∈ L} 1/(x − a)‖ ≤ |L|·2(k+1)` when every `a` is `1/(k+1)` away. -/
theorem near_logd {m kd : Nat} (hm : 2 * kd + 2 ≤ m) (x : Cx) : ∀ L : List Cx,
    (∀ a, a ∈ L → R.Le (R.ofQ (invSucc kd)) (norm (x + -a))) →
      R.Le (norm (wsumL L m x)) (R.ofQ (mq (L.length * (2 * (kd + 1)))))
  | [], _ => R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _)))
      (R.ofQ_le (ofInt_nonneg _))
  | a :: L, h => by
    have hlow := h a List.mem_cons_self
    let a1 : Apart0 ((x + -a) + -ctr 0 0) := ⟨kd, R.le_trans hlow (R.le_of_eqv (norm_respects (eqv_symm (wsub0 _))))⟩
    have k1 := kern_eq_inv (dsq_of_far (invSucc_nonneg kd) hlow (hmG_mono hm)) a1
    have t : R.Le (norm (wkn a m x)) (R.ofQ (mq (2 * (kd + 1)))) :=
      R.le_of_eqv_of_le (norm_respects k1) (inv_bdK a1 rfl)
    have ih := near_logd hm x L (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add t ih) (R.le_of_eqv ?_))
    show R.Eqv _ (R.ofQ (mq ((L.length + 1) * (2 * (kd + 1)))))
    exact RE.eqv [] (e1 := .add (.const (mq (2 * (kd + 1)))) (.const (mq (L.length * (2 * (kd + 1))))))
      (e2 := .const (mq ((L.length + 1) * (2 * (kd + 1))))) fun v => by qrpr

theorem lin_inv_alg (x a b k : Cx) : Eqv ((x + -a) * (b * k)) ((x * b + -(a * b)) * k) :=
  ⟨RE.eqv [x.re, x.im, a.re, a.im, b.re, b.im, k.re, k.im]
      (e1 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))
        (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))
      (e2 := .add (.mul (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))
          (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.var 6))
        (.neg (.mul (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))
          (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))) (.var 7)))) fun v => by qrpr,
    RE.eqv [x.re, x.im, a.re, a.im, b.re, b.im, k.re, k.im]
      (e1 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))
        (.mul (.add (.var 1) (.neg (.var 3))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))
      (e2 := .add (.mul (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))
          (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.var 7))
        (.mul (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))
          (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))) (.var 6))) fun v => by qrpr⟩

/-- Two inverses of the same number agree. -/
theorem inv_uniq {X u v : Cx} (hu : Eqv (X * u) (ofR (R.ofQ 1))) (hv : Eqv (X * v) (ofR (R.ofQ 1))) : Eqv u v :=
  eqv_trans (eqv_symm (bc_m1 _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hv)) (eqv_trans (cancel_lin _ _ _)
    (eqv_trans (mul_respects hu (eqv_refl _)) (bl_1m _))))

/-- **A far root's term**: `1/(x − a) = b·kern₁(xb)`, `b = 1/a`. -/
theorem far_eq {m mq_ : Nat} {q : Q} (hqQ : Q.Le q (1 + -invSucc mq_)) {x a : Cx} (ap : Apart0 a)
    (hmF : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * dsq 0 0 (x + -a)))
    (hxb : R.Le (norm (x * inv a ap)) (R.ofQ q)) :
    Eqv (wkn a m x) (inv a ap * kern 1 0 (mq_ + 1) (x * inv a ap)) := by
  have hk := kern_mul (far_dsq (Nat.le_refl mq_) (far1 hqQ hxb))
  have hab := mul_inv a ap
  refine inv_uniq (wkn_mul hmF) (eqv_trans (lin_inv_alg _ _ _ _) (eqv_trans (mul_respects
    (add_respects (eqv_refl _) (neg_respects hab)) (eqv_refl _)) hk))

/-- **The far roots' sum is the far sum of W333.** -/
theorem wsum_fLk {m mq_ k : Nat} {q c : Q} (hqQ : Q.Le q (1 + -invSucc mq_)) (hc : 0 < c.num) (hq : 0 < q.num)
    {x : Cx} (hxs : R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q * R.ofQ q * R.ofQ c)) :
    ∀ (L' : List Cx) (hk : ∀ a, a ∈ L' → R.Le (R.ofQ (invSucc k)) (normSq a)),
      (∀ a, a ∈ L' → R.Le (R.ofQ c) (normSq a)) →
      (∀ a, a ∈ L' → R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * dsq 0 0 (x + -a))) →
      Eqv (wsumL L' m x) (fLk (mq_ + 1) (invL k L' hk) x)
  | [], _, _, _ => eqv_refl _
  | a :: L, hk, hfar, hmF => by
    show Eqv (wkn a m x + wsumL L m x) (inv a (apart_of_normSq (hk a List.mem_cons_self)) *
      kern 1 0 (mq_ + 1) (x * inv a (apart_of_normSq (hk a List.mem_cons_self))) + fLk (mq_ + 1) (invL k L _) x)
    exact add_respects (far_eq hqQ _ (hmF a List.mem_cons_self)
      (norm_div_le _ hc hq (hfar a List.mem_cons_self) hxs))
      (wsum_fLk hqQ hc hq hxs L _ (fun b hb => hfar b (List.mem_cons_of_mem _ hb))
        (fun b hb => hmF b (List.mem_cons_of_mem _ hb)))

/-- **Landau's lemma for a monic polynomial**, near roots by distance, far roots by Borel–Carathéodory. -/
theorem poly_logd {p : List Cx} {m K nθ mq_ k : Nat} {L L' : List Cx}
    (hL' : L'.length + 1 ≤ 2 ^ m) (hp : ∀ x, Eqv (peval p x) (prodLin L x * prodLin L' x))
    {R1 ρn Rs q θ c m0 : Q} (hR1 : 0 < R1.num) (hρn : 0 < ρn.num) (hρR : R.Le (R.ofQ ρn) (R.ofQ R1))
    (hg : 0 < ((R1 + -ρn) * (R1 + -ρn)).num) (hRs0 : Q.Le 0 Rs) (hRsR : R.Le (R.ofQ Rs * R.ofQ Rs) (R.ofQ R1 * R.ofQ R1))
    (hc : 0 < c.num) (hq : 0 < q.num) (hck : R.Le (R.ofQ (invSucc k)) (R.ofQ c)) (hm0p : 0 < m0.num)
    (hnear : ∀ a, a ∈ L → R.Le (normSq a) (R.ofQ ρn * R.ofQ ρn)) (hfar : ∀ a, a ∈ L' → R.Le (R.ofQ c) (normSq a))
    {Mb : R} (hMb0 : R.Le (R.ofQ 0) Mb) (hMb : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ R1) * pow (ωm m) j))) Mb)
    (hm0 : R.Le (R.ofQ m0) (normSq (peval p (ofR (R.ofQ 0)))))
    (hq0 : Q.Le 0 q) (hqm : R.Le (R.ofQ q + R.ofQ (invSucc mq_)) (R.ofQ 1))
    (hε : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) L'.length + -R.ofQ 1) (R.ofQ (invSucc 1)))
    (hK : 2 * K < 2 ^ m) (hθ0 : Q.Le 0 θ) (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc nθ)) (R.ofQ 1))
    (hus : R.Le (R.ofQ (mq 2) * (R.ofQ Rs * R.ofQ Rs)) (R.ofQ q * R.ofQ q * R.ofQ c))
    {lam0 : R} (hl0 : R.Le (R.ofQ 0) lam0)
    (hlam : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * Mb)))
      (R.ofQ (TDLean.Constructive.qpw ((R1 + -ρn) * (R1 + -ρn)) L.length * m0) * (R.exp lam0 * R.exp lam0)))
    (hk' : ∀ a, a ∈ L' → R.Le (R.ofQ (invSucc k)) (normSq a))
    {x : Cx} (hx : R.Le (norm x) (R.ofQ θ * R.ofQ Rs))
    (hxs : R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q * R.ofQ q * R.ofQ c))
    {mw kd : Nat} (hmw : 2 * kd + 2 ≤ mw) (hnd : ∀ a, a ∈ L → R.Le (R.ofQ (invSucc kd)) (norm (x + -a)))
    (hmF : ∀ a, a ∈ L' → R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (mw * mw)) * dsq 0 0 (x + -a)))
    (hqQ : Q.Le q (1 + -invSucc mq_)) {β : R} (hβ0 : R.Le (R.ofQ 0) β)
    (hβ : ∀ b, b ∈ invL k L' hk' → R.Le (norm b) β) :
    R.Le (R.ofQ Rs * norm (wsumL L mw x + wsumL L' mw x))
      (R.ofQ Rs * R.ofQ (mq (L.length * (2 * (kd + 1)))) +
        ((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * (R.ofQ (mq (nθ + 1)) * R.ofQ (mq (nθ + 1))) +
          R.ofQ Rs * (R.ofQ (mq L'.length) * (β * (R.pw (R.ofQ q) K * R.ofQ (mq (2 * (mq_ + 1)))))))) := by
  have hs := far_samples hL' hp hR1 hρn hρR hg hRs0 hRsR hc hq hck hm0p hnear hfar hMb0 hMb hm0 hq0 hqm hε hK hθ0 hθ hus hl0 hlam hk'
  have hub : ∀ j, j < 2 ^ m → ∀ b, b ∈ invL k L' hk' → R.Le (norm ((ofR (R.ofQ Rs) * pow (ωm m) j) * b)) (R.ofQ q) :=
    fun j _ b hb => invL_forall (P := fun b => R.Le (norm ((ofR (R.ofQ Rs) * pow (ωm m) j) * b)) (R.ofQ q)) L' hk'
      (fun a ha ap => norm_div_le ap hc hq (hfar a ha) (R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (ns_ωpt m _ j)) hus)) b hb
  have hxb : ∀ b, b ∈ invL k L' hk' → R.Le (norm (x * b)) (R.ofQ q) :=
    fun b hb => invL_forall (P := fun b => R.Le (norm (x * b)) (R.ofQ q)) L' hk'
      (fun a ha ap => norm_div_le ap hc hq (hfar a ha) hxs) b hb
  have hε' : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) (invL k L' hk').length + -R.ofQ 1) (R.ofQ (invSucc 1)) := by
    rw [invL_length]; exact hε
  have fl := far_logd hq0 hqm hqQ hε' hK hRs0 hθ0 hθ hub hxb hβ0 hβ hl0 hs hx
  rw [invL_length] at fl
  have ew := wsum_fLk hqQ hc hq hxs L' hk' hfar hmF
  have nl := near_logd hmw x L hnd
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hRs0) (norm_add_le _ _)) ?_
  refine R.le_of_eqv_of_le (RE.eqv [R.ofQ Rs, norm (wsumL L mw x), norm (wsumL L' mw x)]
    (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    fun v => by qrpr) (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le hRs0) nl)
      (R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (norm_respects ew)) fl))

end Cx

end TDLean.Constructive
