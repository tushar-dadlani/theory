/-
  TDLean.Constructive.CxPolyLowAsm -- **a lower bound for a monic polynomial off its near roots**.

  `p = Π_L (x − a) · Π_{L'} (x − a)` with near roots `|a| ≤ ρ` and far roots `|a|² ≥ c`.  On the circle
  `|w| = R₁ > ρ` the near factor is `≥ (R₁ − ρ)^{|L|}` (`Cx.dist_circ_in`), so the far factor is bounded there,
  hence on the inner circle `|u| = R_s` (`Cx.max_princ`), and after normalising by its value at `0`
  (`Cx.prodLin_norm`) Borel–Carathéodory (`Cx.borel_low`) bounds it below at `x`.  With `|x − a|² ≥ δ²` on the
  near roots: **`(ρ²)^{|L|} |p(x)|² ≥ (δ²)^{|L|} m₀ e^{−2C}/32`** (`Cx.poly_low`), `m₀ ≤ |p(0)|²`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMaxPrinc

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem pw_ofQc (q : Q) : ∀ n, R.Eqv (R.pw (R.ofQ q) n) (R.ofQ (qpw q n))
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.mul_respects (pw_ofQc q n) (R.eqv_refl _)) (ofQ_mulE _ _)

theorem qpw_posN {q : Q} (h : 0 < q.num) : ∀ n, 0 < (qpw q n).num
  | 0 => by show 0 < (1 : Q).num; decide
  | n + 1 => qmul_pos (qpw_posN h n) h

/-- `x² ≤ c² ⇒ x ≤ c` for `c ≥ 1`. -/
theorem R.le_of_sq_le_ge1 {x c : R} (hx : R.Le (R.ofQ 0) x) (hc : R.Le (R.ofQ 1) c) (h : R.Le (x * x) (c * c)) :
    R.Le x c :=
  R.le_of_le_imp fun hcx => by
    have hd := R.sub_nonneg hcx
    have h1 : R.Le (c * (x + -c)) (R.ofQ 0) :=
      R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans (R.mul_le_mul_nonneg hcx hx) h)) (RE.eqv [x, c]
        (e1 := .add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 1) (.var 0))))
        (e2 := .neg (.mul (.var 1) (.add (.var 0) (.neg (.var 1))))) fun v => by qringc) |>
      fun h' => R.le_of_eqv_of_le (RE.eqv [x, c] (e1 := .mul (.var 1) (.add (.var 0) (.neg (.var 1))))
        (e2 := .add (.const 0) (.neg (.neg (.mul (.var 1) (.add (.var 0) (.neg (.var 1))))))) fun v => by qringc)
        (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.neg_le_neg h')) (RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0)))
          (e2 := .const 0) fun v => by first | qr2 | qrh2 | qringc))
    have h2 : R.Le (x + -c) (c * (x + -c)) :=
      R.le_of_eqv_of_le (RE.eqv [x, c] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .mul (.const 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qringc) (R.mul_le_mul_nonneg hc hd)
    exact R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans h2 h1)) (RE.eqv [x, c]
      (e1 := .add (.const 0) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc))

theorem normSq_ge_half (z : Cx) : R.Le (R.ofQ (invSucc 1) * (norm z * norm z)) (normSq z) :=
  R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (norm_sq_le_two z))
    (RE.eqv [normSq z] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .var 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, mq, ofInt]; push_cast; ring)

theorem ofQ_sub_sq (a b : Q) : R.Eqv ((R.ofQ a + -R.ofQ b) * (R.ofQ a + -R.ofQ b)) (R.ofQ ((a + -b) * (a + -b))) :=
  RE.eqv [] (e1 := .mul (.add (.const a) (.neg (.const b))) (.add (.const a) (.neg (.const b))))
    (e2 := .const ((a + -b) * (a + -b))) fun _ => Q.eqv_refl _

theorem ns_far_split {L' : List Cx} {k : Nat} (hk : ∀ a, a ∈ L' → R.Le (R.ofQ (invSucc k)) (normSq a)) (x : Cx) :
    R.Eqv (normSq (prodLin L' x)) (normSq (prodLin L' (ofR (R.ofQ 0))) * normSq (prodL (invL k L' hk) x)) :=
  R.eqv_trans (normSq_respects (prodLin_norm k x L' hk)) (normSq_mul _ _)

theorem qle_of_pos {x : Q} (h : 0 < x.num) : Q.Le 0 x := by
  unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

/-- **A monic polynomial off its near roots**: `(ρ²)^{|L|}|p(x)|² ≥ (δ²)^{|L|} m₀ · ½ (e^{−C}/4)²`. -/
theorem poly_low {p : List Cx} {m K nθ mq_ k : Nat} {L L' : List Cx}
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
      (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length * m0) * (R.exp lam0 * R.exp lam0)))
    {x : Cx} (hx : R.Le (norm x) (R.ofQ θ * R.ofQ Rs))
    (hxs : R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q * R.ofQ q * R.ofQ c))
    {δ2 : R} (hδ0 : R.Le (R.ofQ 0) δ2) (hδ : ∀ a, a ∈ L → R.Le δ2 (normSq (x + -a))) :
    R.Le (R.pw δ2 L.length * (R.ofQ m0 * (R.ofQ (invSucc 1) *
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
    have hu : R.Le (normSq (ofR (R.ofQ Rs) * pow (ωm m) j)) (R.ofQ R1 * R.ofQ R1) :=
      R.le_of_eqv_of_le (ns_ωpt m _ j) hRsR
    have hmax := max_princ _ hlen' (R.ofQ R1) hY0 hY hu
    have hz := normSq_nn (prodL (invL k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))
    have e1 := ns_far_split hk' (ofR (R.ofQ Rs) * pow (ωm m) j)
    -- `G |f(u)|² ≤ M² M_b`
    have hGu : R.Le (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length) * normSq (prodLin L' (ofR (R.ofQ Rs) * pow (ωm m) j)))
        (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * Mb) := by
      refine cancel_qmul hgp (R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv hmax ?_))
      · exact R.eqv_trans (RE.eqv [R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length),
          normSq (prodLin L' (ofR (R.ofQ Rs) * pow (ωm m) j))]
          (e1 := .mul (.var 0) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1)) fun v => by qringc)
          (R.eqv_symm (R.eqv_trans (normSq_respects (eqv_trans (peval_pscale _ _ _) (mul_respects (eqv_refl _)
            (peval_plin L' _)))) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (jc_nsofR _) (R.eqv_refl _)))))
      · exact RE.eqv [R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length), Mb]
          (e1 := .mul (.mul (.const (mq (2 ^ m))) (.const (mq (2 ^ m)))) (.mul (.var 0) (.var 1)))
          (e2 := .mul (.var 0) (.mul (.mul (.const (mq (2 ^ m))) (.const (mq (2 ^ m)))) (.var 1))) fun v => by qringc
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
  have hLx := prodLin_circ_low hδ0 L hδ
  refine R.le_of_le_of_eqv (rmul_le2 hLx (rmul_le2 h0 hbx (R.le_trans (R.ofQ_le (qle_of_pos hm0p)) h0)
    (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.mul_nonneg hb0 hb0))) (normSq_nn _) (R.mul_nonneg (R.ofQ_le (qle_of_pos hm0p))
      (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.mul_nonneg hb0 hb0)))) ?_
  refine R.eqv_trans (RE.eqv [normSq (prodLin L x), R.pw (R.ofQ ρn * R.ofQ ρn) L.length, normSq (prodLin L' (ofR (R.ofQ 0))),
    normSq (prodL (invL k L' hk') x)] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 3)))) fun v => by qringc) ?_
  exact R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (normSq_respects (hp x)) (R.eqv_trans (normSq_mul _ _)
    (R.mul_respects (R.eqv_refl _) (ns_far_split hk' x)))))

end Cx

end TDLean.Constructive
