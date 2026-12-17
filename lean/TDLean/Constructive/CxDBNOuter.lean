/-
  TDLean.Constructive.CxDBNOuter -- **W1225: the outer factor and the scaled inner model** (de Bruijn plan,
  Part D, step 5: the substitute for the Hadamard product).

  The outer roots `o` of the model have `‖o‖ ≥ r + 2`. On `‖w‖ ≤ ρ²`:
  * `Cx.dbo_wu`: `o·u = 1` gives `‖w·u‖ ≤ η = 2ρ²/(r+2)`;
  * **`Cx.dbo_outer`**: `Π_{Lo}(w − o) = c·q(w)` with one constant `c` and `‖q(w) − 1‖ ≤ 2|Lo|·η` (each factor is
    `(−o)(1 − w/o)`; no Borel–Carathéodory, no Jensen: the number of outer roots enters only through `|Lo| ≤ N+1`);
  * **`Cx.dbo_approx`**: with `κ = dbmA(N+1)·c`, the inner model `V = plin (dbrL Li)` satisfies
    `‖κ·V(z) − H_0(z)‖ ≤ 2·(2K_ρ + τ)·θ + τ` on `‖z‖ ≤ ρ`, where `θ = 2(N+1)η ≤ ½`, `τ` is the tail
    (`dbt_H0`) and `K_ρ = hdK 0 ρ` bounds the truncated series on the disc.

  The zeros of `ξ` are never data; only roots of polynomials are. Unconditional; RH is open.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDBNSplit
import TDLean.Constructive.CxDBNConv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **One outer factor**: `o·u = 1`, `‖o‖ ≥ r + 2`, `‖w‖ ≤ ρ²` give `‖w·u‖ ≤ 2ρ²/(r+2)`. -/
theorem dbo_wu {o u w : Cx} {ρ r : Nat} (hou : Eqv (o * u) (ofR (R.ofQ 1)))
    (ho : R.Le (R.ofQ (mq (r + 2))) (norm o)) (hw : R.Le (norm w) (R.ofQ (mq (ρ * ρ)))) :
    R.Le (norm (w * u)) (R.ofQ (mq (2 * ρ * ρ) * invSucc (r + 1))) := by
  -- `|wu|²·|o|² = |w|²`
  have n1 : R.Eqv (normSq (o * u)) (R.ofQ 1) :=
    R.eqv_trans (normSq_respectsL hou) (RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0)))
      (e2 := .const 1) fun v => by dbq)
  have e1 : R.Eqv (normSq (w * u) * normSq o) (normSq w) :=
    R.eqv_trans (R.mul_respects (normSq_mul w u) (R.eqv_refl _)) (R.eqv_trans (RE.eqv [normSq w, normSq u, normSq o]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 2) (.var 1))) fun v => by dbq)
      (R.eqv_trans (R.mul_respects (R.eqv_refl (normSq w)) (R.eqv_trans (R.eqv_symm (normSq_mul o u)) n1))
        (RE.eqv [normSq w] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by dbq)))
  have hR : Q.Le 0 (mq (r + 2)) := ofInt_nonneg _
  have ho2 := rmul_le2 ho ho (R.le_trans (R.ofQ_le hR) ho) (R.ofQ_le hR)
  have hwu2 := norm_sq_le_two (w * u)
  have hoo := R.le_trans ho2 (norm_sq_le_two o)
  -- `(‖wu‖(r+2))² ≤ 4|w|² ≤ (2ρ²)²`
  have h1 : R.Le ((norm (w * u) * R.ofQ (mq (r + 2))) * (norm (w * u) * R.ofQ (mq (r + 2))))
      (R.ofQ (mq (2 * ρ * ρ)) * R.ofQ (mq (2 * ρ * ρ))) := by
    have s1 : R.Le ((norm (w * u) * norm (w * u)) * (R.ofQ (mq (r + 2)) * R.ofQ (mq (r + 2))))
        ((R.ofQ (mq 2) * normSq (w * u)) * (R.ofQ (mq 2) * normSq o)) :=
      rmul_le2 hwu2 hoo (R.le_trans (R.mul_self_nonneg _) hwu2) (R.mul_nonneg (R.ofQ_le hR) (R.ofQ_le hR))
    have s2 : R.Eqv ((R.ofQ (mq 2) * normSq (w * u)) * (R.ofQ (mq 2) * normSq o)) (R.ofQ (mq 4) * normSq w) :=
      R.eqv_trans (RE.eqv [normSq (w * u), normSq o] (e1 := .mul (.mul (.const (mq 2)) (.var 0))
        (.mul (.const (mq 2)) (.var 1))) (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.var 1))) fun v => by dbq)
        (R.mul_respects (R.eqv_refl _) e1)
    have hn := rmul_le2 hw hw (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)
    have s3 : R.Le (R.ofQ (mq 4) * normSq w) (R.ofQ (mq 4) * (R.ofQ (mq (ρ * ρ)) * R.ofQ (mq (ρ * ρ)))) :=
      R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 4)) (R.le_trans (normSq_le_norm_sq w) hn)
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans s1 (R.le_trans (R.le_of_eqv s2) (R.le_trans s3 (R.le_of_eqv ?_))))
    · exact RE.eqv [norm (w * u)] (e1 := .mul (.mul (.var 0) (.const (mq (r + 2)))) (.mul (.var 0) (.const (mq (r + 2)))))
        (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (r + 2))) (.const (mq (r + 2))))) fun v => by dbq
    · exact RE.eqv [] (e1 := .mul (.const (mq 4)) (.mul (.const (mq (ρ * ρ))) (.const (mq (ρ * ρ)))))
        (e2 := .mul (.const (mq (2 * ρ * ρ))) (.const (mq (2 * ρ * ρ)))) fun v => by dbq
  have h2 := dbn_sqrt_le (R.mul_nonneg (norm_nonneg _) (R.ofQ_le hR)) (R.ofQ_le (ofInt_nonneg _)) h1
  have h3 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg (r + 1))) h2
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_of_eqv ?_))
  · exact RE.eqv [norm (w * u)] (e1 := .var 0) (e2 := .mul (.const (invSucc (r + 1))) (.mul (.var 0)
      (.const (mq (r + 2))))) fun v => by dbq
  · exact RE.eqv [] (e1 := .mul (.const (invSucc (r + 1))) (.const (mq (2 * ρ * ρ))))
      (e2 := .const (mq (2 * ρ * ρ) * invSucc (r + 1))) fun v => by dbq

/-- One step of the product bound: `‖q' − 1‖ ≤ 2kη`, `‖x‖ ≤ η`, `2kη ≤ 1` give `‖(1 − x)q' − 1‖ ≤ 2(k+1)η`. -/
theorem dbo_step {q' x : Cx} {η : Q} {k : Nat} (hη : Q.Le 0 η) (hk : Q.Le (mq (2 * k) * η) 1)
    (hq : R.Le (norm (q' + -ofR (R.ofQ 1))) (R.ofQ (mq (2 * k) * η))) (hx : R.Le (norm x) (R.ofQ η)) :
    R.Le (norm ((ofR (R.ofQ 1) + -x) * q' + -ofR (R.ofQ 1))) (R.ofQ (mq (2 * (k + 1)) * η)) := by
  have e : Eqv ((ofR (R.ofQ 1) + -x) * q' + -ofR (R.ofQ 1))
      ((q' + -ofR (R.ofQ 1)) + -(x * (ofR (R.ofQ 1) + (q' + -ofR (R.ofQ 1))))) :=
    CE.eqv [x, q'] (e1 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1)) (.neg (.const 1)))
      (e2 := .add (.add (.var 1) (.neg (.const 1))) (.neg (.mul (.var 0) (.add (.const 1) (.add (.var 1) (.neg (.const 1)))))))
      (fun v => by dbc) (fun v => by dbc)
  have h1 : R.Le (norm (ofR (R.ofQ 1) + (q' + -ofR (R.ofQ 1)))) (R.ofQ 1 + R.ofQ (mq (2 * k) * η)) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv norm_ofR_one) hq)
  have h2 := R.le_trans (norm_mul_le _ _) (rmul_le2 hx h1 (R.ofQ_le hη) (norm_nonneg _))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hq
    (R.le_of_eqv_of_le (norm_neg _) h2)) ?_))
  -- `2kη + η(1 + 2kη) ≤ 2(k+1)η`
  have hq2 : Q.Le (η * (mq (2 * k) * η)) (η * 1) := Q.mul_le_mul_left' hη hk
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (2 * k) * η)) (.mul (.const η)
      (.add (.const 1) (.const (mq (2 * k) * η)))))
    (e2 := .add (.add (.const (mq (2 * k) * η)) (.const η)) (.const (η * (mq (2 * k) * η)))) fun v => by
      simp only [RE.ev]; generalize η = a; generalize mq (2 * k) = b
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, Int.natCast_mul]; push_cast; iring))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le hq2)) (R.le_of_eqv ?_))
  refine RE.eqv [] (e1 := .add (.add (.const (mq (2 * k) * η)) (.const η)) (.const (η * 1)))
    (e2 := .const (mq (2 * (k + 1)) * η)) fun v => by
      simp only [RE.ev]; generalize η = a
      unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, Int.natCast_mul]; push_cast; iring

theorem dbo_q_mono {η : Q} (hη : Q.Le 0 η) {a b : Nat} (h : a ≤ b) : Q.Le (mq a * η) (mq b * η) := by
  have := Q.mul_le_mul_left' hη (jg_mq_nat_le h)
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans this (Q.le_of_eqv ?_)) <;>
    (generalize η = x; unfold Q.Eqv; simp only [mul_num, mul_den]; iring)

/-- **The outer product**: `Π_{Lo}(w − o) = c·q(w)` with `‖q(w) − 1‖ ≤ 2|Lo|·η` on `‖w‖ ≤ ρ²`. -/
theorem dbo_outer (ρ r : Nat) : ∀ (Lo : List Cx), (∀ o, o ∈ Lo → R.Le (R.ofQ (mq (r + 2))) (norm o)) →
    Q.Le (mq (2 * Lo.length) * (mq (2 * ρ * ρ) * invSucc (r + 1))) 1 →
    ∃ c : Cx, ∀ w, R.Le (norm w) (R.ofQ (mq (ρ * ρ))) → ∃ q : Cx, Eqv (prodLin Lo w) (c * q) ∧
      R.Le (norm (q + -ofR (R.ofQ 1))) (R.ofQ (mq (2 * Lo.length) * (mq (2 * ρ * ρ) * invSucc (r + 1))))
  | [], _, _ => ⟨ofR (R.ofQ 1), fun w _ => ⟨ofR (R.ofQ 1),
      CE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) (fun v => by dbc) (fun v => by dbc),
      R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
        (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))))⟩⟩
  | o :: Lo, ho, hn => by
    have hη : Q.Le 0 (mq (2 * ρ * ρ) * invSucc (r + 1)) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
    have hn' : Q.Le (mq (2 * Lo.length) * (mq (2 * ρ * ρ) * invSucc (r + 1))) 1 :=
      Q.le_trans (dbo_q_mono hη (by simp only [List.length_cons]; omega)) hn
    obtain ⟨c', hc'⟩ := dbo_outer ρ r Lo (fun o' h' => ho o' (List.mem_cons_of_mem _ h')) hn'
    have ho1 := ho o List.mem_cons_self
    have ap : Apart0 o := ⟨0, R.le_trans (R.ofQ_le (show Q.Le (invSucc 0) (mq (r + 2)) by
      unfold Q.Le invSucc mq ofInt; simp only; push_cast; omega)) ho1⟩
    refine ⟨-o * c', fun w hw => ?_⟩
    obtain ⟨q', hq'1, hq'2⟩ := hc' w hw
    have hou := mul_inv o ap
    refine ⟨(ofR (R.ofQ 1) + -(w * inv o ap)) * q', ?_, ?_⟩
    · show Eqv ((w + -o) * prodLin Lo w) _
      refine eqv_trans (mul_respects (eqv_refl _) hq'1) ?_
      have e1 : Eqv (w + -o) (-o * (ofR (R.ofQ 1) + -(w * inv o ap))) := by
        refine eqv_trans ?_ (eqv_symm (CE.eqv [o, w, inv o ap]
          (e1 := .mul (.neg (.var 0)) (.add (.const 1) (.neg (.mul (.var 1) (.var 2)))))
          (e2 := .add (.mul (.var 1) (.mul (.var 0) (.var 2))) (.neg (.var 0))) (fun v => by dbc) (fun v => by dbc)))
        refine add_respects ?_ (eqv_refl _)
        exact eqv_symm (eqv_trans (mul_respects (eqv_refl w) hou) (mul_one_eqv w))
      refine eqv_trans (mul_respects e1 (eqv_refl _)) ?_
      exact CE.eqv [-o, ofR (R.ofQ 1) + -(w * inv o ap), c', q'] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
        (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by dbc) (fun v => by dbc)
    · have hx := dbo_wu hou ho1 hw
      have hk : Q.Le (mq (2 * Lo.length) * (mq (2 * ρ * ρ) * invSucc (r + 1))) 1 := hn'
      have := dbo_step hη hk hq'2 hx
      simpa only [List.length_cons] using this

/-! ## The scaled inner model -/

theorem dbo_zz_norm {z : Cx} {ρ : Nat} (hz : R.Le (norm z) (R.ofQ (mq ρ))) :
    R.Le (norm (z * z)) (R.ofQ (mq (ρ * ρ))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hz hz (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq ρ)) (.const (mq ρ))) (e2 := .const (mq (ρ * ρ))) fun v => by dbq)))

/-- The truncated series is bounded on the disc. -/
theorem dbo_P_bd {ρ : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq ρ))) (M : Nat) :
    R.Le (norm (dbzP M z)) (R.ofQ (mq (2 * hdK (R.bound (R.ofQ 0)) ρ))) := by
  have hy := dbz_norm_cI z hz
  have e1 : Eqv (dbzP M z) (dsum (dbTerm (dbHw (R.ofQ 0)) (cI * z)) M) :=
    dsum_respects (fun m => mul_respects (eqv_refl _) (eqv_symm (dbV_zero m (cI * z)))) M
  exact R.le_of_eqv_of_le (norm_respects e1) (dbv_geo (dbTerm_bd (dbHw_bd (R.ofQ 0)) hy) M)

/-- The algebra of the approximation: `M = A·q`, `‖q − 1‖ ≤ θ ≤ ½`, `‖M‖ ≤ P`, `‖M − H‖ ≤ τ` give
  `‖A − H‖ ≤ 2Pθ + τ`. -/
theorem dbo_alg {A q Mv H : Cx} {θ P τ : Q} (hθ0 : Q.Le 0 θ) (hθ : Q.Le θ (invSucc 1)) (hM : Eqv Mv (A * q))
    (hq : R.Le (norm (q + -ofR (R.ofQ 1))) (R.ofQ θ)) (hP : R.Le (norm Mv) (R.ofQ P))
    (hH : R.Le (norm (Mv + -H)) (R.ofQ τ)) :
    R.Le (norm (A + -H)) (R.ofQ (mq 2 * P * θ + τ)) := by
  -- `A − M = −A(q − 1)`
  have eA : Eqv (A + -Mv) (-(A * (q + -ofR (R.ofQ 1)))) :=
    eqv_trans (add_respects (eqv_refl _) (neg_respects hM)) (CE.eqv [A, q]
      (e1 := .add (.var 0) (.neg (.mul (.var 0) (.var 1))))
      (e2 := .neg (.mul (.var 0) (.add (.var 1) (.neg (.const 1))))) (fun v => by dbc) (fun v => by dbc))
  have hAM : R.Le (norm (A + -Mv)) (norm A * R.ofQ θ) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects eA) (norm_neg _))
      (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) hq))
  -- `‖A‖ ≤ 2‖M‖`
  have eA2 : Eqv A (Mv + (A + -Mv)) :=
    CE.eqv [A, Mv] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (fun v => by dbc) (fun v => by dbc)
  have hA1 : R.Le (norm A) (R.ofQ P + norm A * R.ofQ θ) :=
    R.le_of_eqv_of_le (norm_respects eA2) (R.le_trans (norm_add_le _ _) (R.add_le_add hP hAM))
  have hA2 : R.Le (norm A) (R.ofQ (mq 2 * P)) := by
    have h3 : R.Le (norm A * R.ofQ θ) (norm A * R.ofQ (invSucc 1)) := R.mul_le_mul_left' (norm_nonneg _) (R.ofQ_le hθ)
    have h4 := R.le_trans hA1 (R.add_le_add (R.le_refl _) h3)
    have h5 := R.add_le_add h4 (R.le_refl (-(norm A * R.ofQ (invSucc 1))))
    have h6 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) h5
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h6 (R.le_of_eqv ?_))
    · exact RE.eqv [norm A] (e1 := .var 0) (e2 := .mul (.const (mq 2)) (.add (.var 0)
        (.neg (.mul (.var 0) (.const (invSucc 1)))))) fun v => by dbq
    · exact RE.eqv [norm A] (e1 := .mul (.const (mq 2)) (.add (.add (.const P) (.mul (.var 0) (.const (invSucc 1))))
        (.neg (.mul (.var 0) (.const (invSucc 1)))))) (e2 := .const (mq 2 * P)) fun v => by
          simp only [RE.ev]; generalize P = p; generalize v 0 = y
          unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
            Int.natCast_mul]; push_cast; iring
  have eH : Eqv (A + -H) ((A + -Mv) + (Mv + -H)) :=
    CE.eqv [A, Mv, H] (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1)))
      (.add (.var 1) (.neg (.var 2)))) (fun v => by dbc) (fun v => by dbc)
  refine R.le_of_eqv_of_le (norm_respects eH) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans hAM (R.mul_le_mul_nonneg hA2 (R.ofQ_le hθ0))) hH) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq 2 * P)) (.const θ)) (.const τ)) (e2 := .const (mq 2 * P * θ + τ))
    fun v => by
      simp only [RE.ev]; generalize P = p; generalize θ = t; generalize τ = s
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]

theorem dbo_len_le {N e r : Nat} : ((dbsL N e).filter (fun a => !dbsIn r a)).length ≤ N + 1 := by
  rw [← dbsL_len N e]; exact List.length_filter_le _ _

/-- **The scaled inner model approximates `H_0` on the disc**: for some `κ`, on `‖z‖ ≤ ρ`,
  `‖κ·V(z) − H_0(z)‖ ≤ 2(2K_ρ + τ)θ + τ`, `V = plin (dbrL Li)`, `θ = 2(N+1)·2ρ²/(r+2) ≤ ½`. -/
theorem dbo_approx {N e U V r ρ : Nat} (he : R.Le (R.ofQ (invSucc e)) (hdA (N + 1)))
    (hN : U * U ≤ 2 * (4 * 4 * V * (N + 1 + 1))) (hρU : ρ ≤ U)
    (hθ : Q.Le (mq (2 * (N + 1)) * (mq (2 * ρ * ρ) * invSucc (r + 1))) (invSucc 1))
    (hout : ∀ a, a ∈ dbsL N e → dbsIn r a = false → R.Le (R.ofQ (mq (r + 2))) (norm a)) :
    ∃ κ : Cx, ∀ z, R.Le (norm z) (R.ofQ (mq ρ)) →
      R.Le (norm (κ * peval (plin (dbrL (dbsLi N e r))) z + -Hdb (R.ofQ 0) z))
        (R.ofQ (mq 2 * (mq (2 * hdK (R.bound (R.ofQ 0)) ρ) + mq (dbmC (4 * V) (cxM jq + 7)) *
          liPq (invSucc 1) (N + 1)) * (mq (2 * (N + 1)) * (mq (2 * ρ * ρ) * invSucc (r + 1))) +
          mq (dbmC (4 * V) (cxM jq + 7)) * liPq (invSucc 1) (N + 1))) := by
  have hη : Q.Le 0 (mq (2 * ρ * ρ) * invSucc (r + 1)) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hlen := @dbo_len_le N e r
  have hθ1 : Q.Le (mq (2 * ((dbsL N e).filter (fun a => !dbsIn r a)).length) * (mq (2 * ρ * ρ) * invSucc (r + 1))) 1 :=
    Q.le_trans (dbo_q_mono hη (Nat.mul_le_mul_left 2 hlen)) (Q.le_trans hθ (invSucc_le_one 1))
  obtain ⟨c, hc⟩ := dbo_outer ρ r _ (fun o ho => by
    have ho' := List.mem_filter.mp ho
    exact hout o ho'.1 (dbs_not ho'.2)) hθ1
  refine ⟨dbmA (N + 1) * c, fun z hz => ?_⟩
  have hw := dbo_zz_norm hz
  obtain ⟨q, hq1, hq2⟩ := hc (z * z) hw
  -- the factorisation `M(z²) = (κ·V(z))·q`
  have hM : Eqv (dbzP (N + 1) z) ((dbmA (N + 1) * c * peval (plin (dbrL (dbsLi N e r))) z) * q) := by
    refine eqv_trans (eqv_symm (dbm_zz _ z)) (eqv_trans (eqv_symm (dbmL_eval he (z * z))) ?_)
    refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (dbsL_spec N e (z * z))
      (eqv_trans (prodLin_filter (dbsIn r) (z * z) _) (mul_respects (eqv_refl _) hq1)))) ?_
    have eV : Eqv (peval (plin (dbrL (dbsLi N e r))) z) (prodLin (dbsLi N e r) (z * z)) :=
      eqv_trans (peval_plin _ z) (dbrL_prod _ z)
    refine eqv_trans ?_ (mul_respects (mul_respects (eqv_refl _) (eqv_symm eV)) (eqv_refl _))
    exact CE.eqv [dbmA (N + 1), prodLin (dbsLi N e r) (z * z), c, q]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (e2 := .mul (.mul (.mul (.var 0) (.var 2)) (.var 1)) (.var 3)) (fun v => by dbc) (fun v => by dbc)
  have hzU : R.Le (norm z) (R.ofQ (mq U)) := R.le_trans hz (R.ofQ_le (jg_mq_nat_le hρU))
  have ht := dbt_H0 hN z hzU
  have hP : R.Le (norm (dbzP (N + 1) z)) (R.ofQ (mq (2 * hdK (R.bound (R.ofQ 0)) ρ))) := dbo_P_bd hz _
  have hlenq : Q.Le (mq (2 * ((dbsL N e).filter (fun a => !dbsIn r a)).length) * (mq (2 * ρ * ρ) * invSucc (r + 1)))
      (mq (2 * (N + 1)) * (mq (2 * ρ * ρ) * invSucc (r + 1))) := dbo_q_mono hη (Nat.mul_le_mul_left 2 hlen)
  have hq3 := R.le_trans hq2 (R.ofQ_le hlenq)
  have hP' : R.Le (norm (dbzP (N + 1) z)) (R.ofQ (mq (2 * hdK (R.bound (R.ofQ 0)) ρ) +
      mq (dbmC (4 * V) (cxM jq + 7)) * liPq (invSucc 1) (N + 1))) :=
    R.le_trans hP (R.ofQ_le (Q.le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) (ls_pq_nonneg (invSucc_nonneg 1) _))))
  exact dbo_alg (Q.mul_nonneg (ofInt_nonneg _) hη) hθ hM hq3 hP' ht

end Cx

end TDLean.Constructive
