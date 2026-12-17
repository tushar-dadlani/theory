/-
  TDLean.Constructive.CxMaxPrinc4 -- **the maximum principle without `M²` inside half the circle** (W669).

  `Cx.max_princ` bounds `|p(u)|² ≤ M² max_j |p(Rω^j)|²` for `|u| ≤ R` (`M = 2^m` samples). For `2|u| ≤ R` the
  coefficients `|c_k u^k|² ≤ 4^{−k} max` sum geometrically: `|Σ z_k|² ≤ 2|z_0|² + 2|Σ_{k≥1} z_k|²` (`Cx.ns_dsum_geo`)
  gives **`|p(u)|² ≤ 4 max_j |p(Rω^j)|²`** (`Cx.max_princ4`), with no dependence on the number of samples.
  `Cx.poly_low4`, `Cx.poly_pt_exact4`: `Cx.poly_low`, `Cx.poly_pt_exact` with `4` for `M²`, so the `λ` inequality of
  the Jensen route no longer pays `4^m`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNearFar
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`|Σ_{k ≤ N} z_k|² ≤ 4Y` when `4^k |z_k|² ≤ Y`.** -/
theorem ns_dsum_geo : ∀ (N : Nat) (z : Nat → Cx) {Y : R}, R.Le (R.ofQ 0) Y →
    (∀ k, k ≤ N → R.Le (R.pw (R.ofQ (mq 4)) k * normSq (z k)) Y) →
    R.Le (normSq (dsum z N)) (R.ofQ (mq 4) * Y)
  | 0, z, Y, hY, h => by
    have h0 := h 0 (Nat.le_refl 0)
    have h14 : R.Le (R.ofQ 1 * Y) (R.ofQ (mq 4) * Y) :=
      R.mul_le_mul_nonneg (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) hY
    refine R.le_trans (R.le_of_eqv (RE.eqv [normSq (z 0)] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      fun v => by qringc)) (R.le_trans h0 (R.le_trans (R.le_of_eqv (RE.eqv [Y] (e1 := .var 0)
        (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)) h14))
  | N + 1, z, Y, hY, h => by
    have hY' : R.Le (R.ofQ 0) (R.ofQ (invSucc 3) * Y) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) hY
    have ih := ns_dsum_geo N (fun n => z (n + 1)) hY' (fun k hk => by
      have h1 := h (k + 1) (by omega)
      refine R.le_of_eqv_of_le ?_ (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) h1)
      exact RE.eqv [R.pw (R.ofQ (mq 4)) k, normSq (z (k + 1))] (e1 := .mul (.var 0) (.var 1))
        (e2 := .mul (.const (invSucc 3)) (.mul (.mul (.var 0) (.const (mq 4))) (.var 1))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, mq, ofInt]; push_cast; iring)
    have h0 := h 0 (by omega)
    have h0' : R.Le (normSq (z 0)) Y := R.le_trans (R.le_of_eqv (RE.eqv [normSq (z 0)] (e1 := .var 0)
      (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)) h0
    have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
    refine R.le_of_eqv_of_le (normSq_respects (dsum_succ z N)) (R.le_trans (ns_add2 _ _) (R.le_trans
      (R.add_le_add (R.mul_le_mul_left' h2 h0') (R.mul_le_mul_left' h2 ih)) (R.le_of_eqv ?_)))
    exact RE.eqv [Y] (e1 := .add (.mul (.const (mq 2)) (.var 0))
        (.mul (.const (mq 2)) (.mul (.const (mq 4)) (.mul (.const (invSucc 3)) (.var 0)))))
      (e2 := .mul (.const (mq 4)) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc, mq, ofInt]; push_cast; iring

section
variable {m : Nat}

/-- **The maximum principle inside half the circle**: `|p(u)|² ≤ 4 max_j |p(Rω^j)|²` for `4|u|² ≤ R²`. -/
theorem max_princ4 (p : List Cx) (hp : p.length ≤ 2 ^ m) (r : R) {Y : R} (hY0 : R.Le (R.ofQ 0) Y)
    (hY : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR r * pow (ωm m) j))) Y) {u : Cx}
    (hu : R.Le (R.ofQ (mq 2) * R.ofQ (mq 2) * normSq u) (r * r)) :
    R.Le (normSq (peval p u)) (R.ofQ (mq 2) * R.ofQ (mq 2) * Y) := by
  obtain ⟨K, hK⟩ : ∃ K, 2 ^ m = K + 1 := ⟨2 ^ m - 1, by have := @Nat.one_le_two_pow m; omega⟩
  have e := peval_dsum p u K (by omega)
  have h4 : R.Eqv (R.ofQ (mq 4) * Y) (R.ofQ (mq 2) * R.ofQ (mq 2) * Y) := RE.eqv [Y] (e1 := .mul (.const (mq 4)) (.var 0))
    (e2 := .mul (.mul (.const (mq 2)) (.const (mq 2))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring
  refine R.le_of_eqv_of_le (normSq_respects e) (R.le_of_le_of_eqv (ns_dsum_geo K _ hY0 (fun k hk => ?_)) h4)
  have hc := coef_bd p hp r hY0 hY (k := k) (by omega)
  have h44 : R.Eqv (R.ofQ (mq 4)) (R.ofQ (mq 2) * R.ofQ (mq 2)) := RE.eqv [] (e1 := .const (mq 4))
    (e2 := .mul (.const (mq 2)) (.const (mq 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast
  have e1 : R.Eqv (R.pw (R.ofQ (mq 4)) k * normSq (pcoef p k * pow u k))
      (normSq (pcoef p k) * R.pw (R.ofQ (mq 2) * R.ofQ (mq 2) * normSq u) k) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _)
      (normSq_pow _ _)))) (R.eqv_trans (RE.eqv [R.pw (R.ofQ (mq 4)) k, normSq (pcoef p k), R.pw (normSq u) k]
        (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qringc)
      (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (R.pw_respects h44 k) (R.eqv_refl _))
        (R.eqv_symm (R.pw_mul _ _ k)))))
  have h2 : R.Le (normSq (pcoef p k) * R.pw (R.ofQ (mq 2) * R.ofQ (mq 2) * normSq u) k) (normSq (pcoef p k) * R.pw (r * r) k) :=
    R.mul_le_mul_left' (normSq_nn _) (R.pw_mono (R.mul_nonneg (R.mul_self_nonneg _) (normSq_nn _)) hu k)
  have e3 : R.Eqv (normSq (pcoef p k) * R.pw (r * r) k) (normSq (bcc (pcoef p) r k)) :=
    R.eqv_symm (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (normSq_pow _ _)
      (R.pw_respects (jc_nsofR _) k))))
  exact R.le_of_eqv_of_le e1 (R.le_trans h2 (R.le_of_eqv_of_le e3 hc))

end

/-- **`Cx.poly_low` with the factor `4` for `M²`** (`Cx.max_princ4`), for an inner radius `2R_s ≤ R₁`. -/
theorem poly_low4 {p : List Cx} {m K nθ mq_ k : Nat} {L L' : List Cx}
    (hL' : L'.length + 1 ≤ 2 ^ m) (hp : ∀ x, Eqv (peval p x) (prodLin L x * prodLin L' x))
    {R1 ρn Rs q θ c m0 : Q} (hR1 : 0 < R1.num) (hρn : 0 < ρn.num) (hρR : R.Le (R.ofQ ρn) (R.ofQ R1))
    (hg : 0 < ((R1 + -ρn) * (R1 + -ρn)).num) (hRs0 : Q.Le 0 Rs) (hRsR : R.Le (R.ofQ (mq 2) * R.ofQ (mq 2) * (R.ofQ Rs * R.ofQ Rs)) (R.ofQ R1 * R.ofQ R1))
    (hc : 0 < c.num) (hq : 0 < q.num) (hck : R.Le (R.ofQ (invSucc k)) (R.ofQ c)) (hm0p : 0 < m0.num)
    (hnear : ∀ a, a ∈ L → R.Le (normSq a) (R.ofQ ρn * R.ofQ ρn)) (hfar : ∀ a, a ∈ L' → R.Le (R.ofQ c) (normSq a))
    {Mb : R} (hMb0 : R.Le (R.ofQ 0) Mb) (hMb : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ R1) * pow (ωm m) j))) Mb)
    (hm0 : R.Le (R.ofQ m0) (normSq (peval p (ofR (R.ofQ 0)))))
    (hq0 : Q.Le 0 q) (hqm : R.Le (R.ofQ q + R.ofQ (invSucc mq_)) (R.ofQ 1))
    (hε : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) L'.length + -R.ofQ 1) (R.ofQ (invSucc 1)))
    (hK : 2 * K < 2 ^ m) (hθ0 : Q.Le 0 θ) (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc nθ)) (R.ofQ 1))
    (hus : R.Le (R.ofQ (mq 2) * (R.ofQ Rs * R.ofQ Rs)) (R.ofQ q * R.ofQ q * R.ofQ c))
    {lam0 : R} (hl0 : R.Le (R.ofQ 0) lam0)
    (hlam : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * (R.ofQ (mq 2) * R.ofQ (mq 2) * Mb)))
      (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length * m0) * (R.exp lam0 * R.exp lam0)))
    {x : Cx} (hx : R.Le (norm x) (R.ofQ θ * R.ofQ Rs))
    (hxs : R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q * R.ofQ q * R.ofQ c))
    {Plow : R} (hLx : R.Le Plow (normSq (prodLin L x))) :
    R.Le (Plow * (R.ofQ m0 * (R.ofQ (invSucc 1) *
        ((R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1))))) *
         (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1)))))))))
      (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * normSq (peval p x)) := by
  have hk' : ∀ a, a ∈ L' → R.Le (R.ofQ (invSucc k)) (normSq a) := fun a ha => R.le_trans hck (hfar a ha)
  have hgp := qpw_posN hg L.length
  have hG0 : R.Le (R.ofQ 0) (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length)) := R.ofQ_le (qle_of_pos hgp)
  have hρ2 : R.Le (R.ofQ 0) (R.ofQ ρn * R.ofQ ρn) := R.mul_self_nonneg _
  -- `G |f(w_i)|² ≤ M_b` on the circle `R₁`, `G = ((R₁ − ρ)²)^{|L|}`, `f` the far factor
  have hGf : ∀ i, i < 2 ^ m → R.Le (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length) *
      normSq (prodLin L' (ofR (R.ofQ R1) * pow (ωm m) i))) Mb := fun i hi => by
    have hw := ns_ωpt m (R.ofQ R1) i
    have hlow := prodLin_circ_low (R.mul_self_nonneg (R.ofQ R1 + -R.ofQ ρn)) L (fun a ha =>
      dist_circ_in hρn hR1 hρR hw (hnear a ha))
    exact R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (R.pw_respects (ofQ_sub_sq _ _) _)
      (pw_ofQc _ _))) hlow) (normSq_nn _)) (R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (normSq_respects (hp _))
        (normSq_mul _ _))) (hMb i hi))
  -- the scaled far factor `G f` has `|G f(w_i)|² ≤ G M_b`
  have hY : ∀ i, i < 2 ^ m → R.Le (normSq (peval (pscale (ofR (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length))) (plin L'))
      (ofR (R.ofQ R1) * pow (ωm m) i))) (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length) * Mb) := fun i hi => by
    refine R.le_of_eqv_of_le (R.eqv_trans (normSq_respects (eqv_trans (peval_pscale _ _ _) (mul_respects (eqv_refl _)
      (peval_plin L' _)))) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (jc_nsofR _) (R.eqv_refl _))))
      (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length),
        normSq (prodLin L' (ofR (R.ofQ R1) * pow (ωm m) i))]
        (e1 := .mul (.mul (.var 0) (.var 0)) (.var 1)) (e2 := .mul (.var 0) (.mul (.var 0) (.var 1))) fun v => by qringc))
        (R.mul_le_mul_left' hG0 (hGf i hi)))
  have hY0 := R.mul_nonneg hG0 hMb0
  have hlen' : (pscale (ofR (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length))) (plin L')).length ≤ 2 ^ m := by
    rw [pscale_length, plin_length]; omega
  -- `|p(0)|²` against the far factor at `0`
  have h0 : R.Le (R.ofQ m0) (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * normSq (prodLin L' (ofR (R.ofQ 0)))) :=
    R.le_trans hm0 (R.le_of_eqv_of_le (R.eqv_trans (normSq_respects (hp _)) (normSq_mul _ _))
      (R.mul_le_mul_nonneg (prodLin_zero_le hρ2 L hnear) (normSq_nn _)))
  have hexp1 : R.Le (R.ofQ 1) (R.exp lam0) := R.le_trans (R.le_of_eqv (RE.eqv [lam0] (e1 := .const 1)
    (e2 := .add (.const 1) (.const 0)) fun v => by first | qr2 | qrh2 | qringc)) (R.le_trans (R.add_le_add (R.le_refl _) hl0)
      (R.one_add_le_exp hl0))
  -- the samples of the normalised far factor are at most `e^{λ₀}`
  have hs : ∀ j, j < 2 ^ m → R.Le (norm (prodL (invL k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))) (R.exp lam0) := by
    intro j hj
    have hu : R.Le (R.ofQ (mq 2) * R.ofQ (mq 2) * normSq (ofR (R.ofQ Rs) * pow (ωm m) j)) (R.ofQ R1 * R.ofQ R1) :=
      R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (ns_ωpt m _ j)) hRsR
    have hmax := max_princ4 _ hlen' (R.ofQ R1) hY0 hY hu
    have hz := normSq_nn (prodL (invL k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))
    have e1 := ns_far_split hk' (ofR (R.ofQ Rs) * pow (ωm m) j)
    -- `G |f(u)|² ≤ M² M_b`
    have hGu : R.Le (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length) * normSq (prodLin L' (ofR (R.ofQ Rs) * pow (ωm m) j)))
        (R.ofQ (mq 2) * R.ofQ (mq 2) * Mb) := by
      refine cancel_qmul hgp (R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv hmax ?_))
      · exact R.eqv_trans (RE.eqv [R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length),
          normSq (prodLin L' (ofR (R.ofQ Rs) * pow (ωm m) j))]
          (e1 := .mul (.var 0) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1)) fun v => by qringc)
          (R.eqv_symm (R.eqv_trans (normSq_respects (eqv_trans (peval_pscale _ _ _) (mul_respects (eqv_refl _)
            (peval_plin L' _)))) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (jc_nsofR _) (R.eqv_refl _)))))
      · exact RE.eqv [R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length), Mb]
          (e1 := .mul (.mul (.const (mq 2)) (.const (mq 2))) (.mul (.var 0) (.var 1)))
          (e2 := .mul (.var 0) (.mul (.mul (.const (mq 2)) (.const (mq 2))) (.var 1))) fun v => by qringc
    -- `G m₀ · 2|z|² ≤ G m₀ e^{2λ₀}`
    have h2 : R.Le (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length * m0) * (R.ofQ (mq 2) *
        normSq (prodL (invL k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))))
        (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length * m0) * (R.exp lam0 * R.exp lam0)) := by
      refine R.le_trans ?_ hlam
      have h3 := R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) hG0) (R.mul_le_mul_nonneg h0 hz)
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_of_eqv_of_le ?_ (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
        (R.mul_le_mul_left' (R.pw_nonneg hρ2 _) hGu))))
      · exact R.eqv_trans (R.mul_respects (R.eqv_symm (ofQ_mulE _ _)) (R.eqv_refl _))
          (RE.eqv [R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length), R.ofQ m0, normSq (prodL (invL k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))]
            (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (mq 2)) (.var 2)))
            (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.var 1) (.var 2))) fun v => by qringc)
      · exact R.eqv_trans (RE.eqv [R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length), R.pw (R.ofQ ρn * R.ofQ ρn) L.length,
          normSq (prodLin L' (ofR (R.ofQ 0))), normSq (prodL (invL k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))]
          (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
          (e2 := .mul (.const (mq 2)) (.mul (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 3))))) fun v => by qringc)
          (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm e1))))
    have h4 := cancel_qmul (qmul_pos hgp hm0p) h2
    exact R.le_of_sq_le_ge1 (norm_nonneg _) hexp1 (R.le_trans (norm_sq_le_two _) h4)
  have hub : ∀ j, j < 2 ^ m → ∀ b, b ∈ invL k L' hk' → R.Le (norm ((ofR (R.ofQ Rs) * pow (ωm m) j) * b)) (R.ofQ q) :=
    fun j _ b hb => invL_forall (P := fun b => R.Le (norm ((ofR (R.ofQ Rs) * pow (ωm m) j) * b)) (R.ofQ q)) L' hk'
      (fun a ha ap => norm_div_le ap hc hq (hfar a ha) (R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (ns_ωpt m _ j)) hus)) b hb
  have hxb : ∀ b, b ∈ invL k L' hk' → R.Le (norm (x * b)) (R.ofQ q) :=
    fun b hb => invL_forall (P := fun b => R.Le (norm (x * b)) (R.ofQ q)) L' hk'
      (fun a ha ap => norm_div_le ap hc hq (hfar a ha) hxs) b hb
  have hε' : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) (invL k L' hk').length + -R.ofQ 1) (R.ofQ (invSucc 1)) := by
    rw [invL_length]; exact hε
  have bl := borel_low hq0 hqm hε' hK hRs0 hθ0 hθ hub hxb hl0 hs hx
  have hb0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1))))) :=
    R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.exp_nonneg _)
  have hbx := R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (rmul_le2 bl bl (norm_nonneg _) hb0))
    (normSq_ge_half _)
  refine R.le_of_le_of_eqv (rmul_le2 hLx (rmul_le2 h0 hbx (R.le_trans (R.ofQ_le (qle_of_pos hm0p)) h0)
    (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.mul_nonneg hb0 hb0))) (normSq_nn _) (R.mul_nonneg (R.ofQ_le (qle_of_pos hm0p))
      (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.mul_nonneg hb0 hb0)))) ?_
  refine R.eqv_trans (RE.eqv [normSq (prodLin L x), R.pw (R.ofQ ρn * R.ofQ ρn) L.length, normSq (prodLin L' (ofR (R.ofQ 0))),
    normSq (prodL (invL k L' hk') x)] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 3)))) fun v => by qringc) ?_
  exact R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (normSq_respects (hp x)) (R.eqv_trans (normSq_mul _ _)
    (R.mul_respects (R.eqv_refl _) (ns_far_split hk' x)))))


/-- **`Cx.poly_pt_exact` with the factor `4` for `M²`** (`Cx.poly_low4`): the `λ` inequality no longer pays `4^m`. -/
theorem poly_pt_exact4 {p : List Cx} {n m K nθ mq_ k N B : Nat} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) (hM : n + 1 ≤ 2 ^ m)
    {τ R1 ρn Rs q θ c m0 : Q} (hR1 : 0 < R1.num) (hρn : 0 < ρn.num) (hρR : R.Le (R.ofQ ρn) (R.ofQ R1))
    (hg : 0 < ((R1 + -ρn) * (R1 + -ρn)).num) (hg1 : R.Le (R.ofQ ((R1 + -ρn) * (R1 + -ρn))) (R.ofQ 1))
    (hρ1 : R.Le (R.ofQ 1) (R.ofQ ρn * R.ofQ ρn))
    (hτ : R.Le (R.ofQ τ + R.ofQ (invSucc N)) (R.ofQ ρn * R.ofQ ρn)) (hτc : R.Le (R.ofQ c) (R.ofQ τ + -R.ofQ (invSucc N)))
    (hRs0 : Q.Le 0 Rs) (hRsR : R.Le (R.ofQ (mq 2) * R.ofQ (mq 2) * (R.ofQ Rs * R.ofQ Rs)) (R.ofQ R1 * R.ofQ R1))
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
    (hlam : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρn * R.ofQ ρn) B * (R.ofQ (mq 2) * R.ofQ (mq 2) * Mb)))
      (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) B * m0) * (R.exp lam0 * R.exp lam0)))
 :
    ((pfactor n p hlen hlead).1.filter (nearB N τ)).length ≤ B ∧
    ∀ x : Cx, R.Le (norm x) (R.ofQ θ * R.ofQ Rs) → R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q * R.ofQ q * R.ofQ c) →
      R.Le (normSq (prodLin ((pfactor n p hlen hlead).1.filter (nearB N τ)) x) *
          (R.ofQ m0 * (R.ofQ (invSucc 1) *
          ((R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1))))) *
           (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1)))))))))
        (R.pw (R.ofQ ρn * R.ofQ ρn) B * normSq (peval p x)) := by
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
  refine ⟨hcount, fun x hx hxs => ?_⟩
  generalize hLd : (pfactor n p hlen hlead).1.filter (nearB N τ) = L at *
  generalize hL'd : (pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a) = L' at *
  obtain ⟨d, hd⟩ : ∃ d, B = L.length + d := ⟨B - L.length, by omega⟩
  have hρ0 : R.Le (R.ofQ 0) (R.ofQ ρn * R.ofQ ρn) := R.mul_self_nonneg _
  have hgq0 : R.Le (R.ofQ 0) (R.ofQ ((R1 + -ρn) * (R1 + -ρn))) := R.ofQ_le (qle_of_pos hg)
  -- the `|L|`-version of `hlam`
  have hlamL : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * (R.ofQ (mq 2) * R.ofQ (mq 2) * Mb)))
      (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length * m0) * (R.exp lam0 * R.exp lam0)) := by
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_nonneg
      (R.le_trans (R.pw_mono_exp hρ1 L.length d) (R.le_of_eqv (by rw [hd]; exact R.eqv_refl _)))
      (R.mul_nonneg (R.mul_self_nonneg _) hMb0))) (R.le_trans hlam (R.mul_le_mul_nonneg ?_
        (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _))))
    refine R.le_of_eqv_of_le (R.eqv_symm (ofQ_mulE _ _)) (R.le_of_le_of_eqv (R.mul_le_mul_nonneg ?_
      (R.ofQ_le (qle_of_pos hm0p))) (ofQ_mulE _ _))
    refine R.le_of_eqv_of_le (R.eqv_symm (pw_ofQc _ _)) (R.le_of_le_of_eqv ?_ (pw_ofQc _ _))
    rw [hd]; exact R.pw_anti hgq0 hg1 L.length d
  have hε' : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) L'.length + -R.ofQ 1) (R.ofQ (invSucc 1)) := by
    have hε0 : R.Le (R.ofQ 1) (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) :=
      R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) fun v => by first | qr2 | qrh2 | qringc)
        (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.add_nonneg (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _))
          (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _)))))
    obtain ⟨e, he⟩ : ∃ e, n = L'.length + e := ⟨n - L'.length, by omega⟩
    refine R.le_trans (R.add_le_add (R.pw_mono_exp hε0 L'.length e) (R.le_refl _)) ?_
    rw [← he]; exact hε
  have pl := poly_low4 (m := m) (K := K) (nθ := nθ) (mq_ := mq_) (k := k) (by omega) hp hR1 hρn hρR hg hRs0 hRsR hc hq hck
    hm0p hnear hfar hMb0 hMb hm0 hq0 hqm hε' hK hθ0 hθ hus hl0 hlamL hx hxs (R.le_refl (normSq (prodLin L x)))
  rw [hd]
  exact R.le_trans pl (R.mul_le_mul_nonneg (R.pw_mono_exp hρ1 L.length d) (normSq_nn _))


end Cx

end TDLean.Constructive
