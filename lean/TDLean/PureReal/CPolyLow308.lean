/-
  TDLean.PureReal.CPolyLow308 -- **H356: lower bounds for polynomials away from their roots, and the maximum principle
  for polynomials, with no axioms at all** (the parts of `TDLean.Constructive.CxPolyLow`, `CxMaxPrinc` and
  `CxPolyLowAsm` that the Hurwitz chain uses): `‖Π(x − a)‖` on a circle from below (`C.prodLin_circ_low`), the
  coefficient extraction and the maximum principle on the samples of a circle (`C.max_princ`), and the assembled lower
  bound `C.poly_low`.

  Guards: `TDLean/Audit/PureRealWave456.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CJensenCirc308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## From `CxPolyLow` -/

theorem pl_lam (s t : R) (w a : C) :
    R.Eqv (s * t * normSq (w + -a)) (normSq (ofR s * w + -(ofR t * a)) + (t + -s) * (s * normSq w + -(t * normSq a))) :=
  RE.eqvQ [w.re, w.im, a.re, a.im, s, t]
    (e1 := (.mul (.mul (.var 4) (.var 5)) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.neg (.var 2)))) (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.neg (.var 3)))))))
    (e2 := (.add (.add (.mul (.add (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.add (.mul (.var 5) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))) (.add (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.add (.mul (.var 5) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))) (.mul (.add (.add (.mul (.var 4) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.add (.mul (.var 5) (.var 3)) (.mul (.const 0) (.var 2))))) (.add (.add (.mul (.var 4) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.add (.mul (.var 5) (.var 3)) (.mul (.const 0) (.var 2))))))) (.mul (.add (.var 5) (.neg (.var 4))) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (.neg (.mul (.var 5) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))))))) (by decide +kernel)
theorem pl_fac (x a b : C) : Eqv ((ofR (R.ofQ 0) + -a) * (ofR (R.ofQ 1) + -(x * b))) (x + -a + -(x * (ofR (R.ofQ 1) + -(a * b)))) :=
  ⟨RE.eqvQ [a.re, a.im, x.re, x.im, b.re, b.im]
    (e1 := (.add (.mul (.add (.const 0) (.neg (.var 0))) (.add (.const 1) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.add (.const 0) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))))
    (e2 := (.add (.add (.var 2) (.neg (.var 0))) (.neg (.add (.mul (.var 2) (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))) (.neg (.mul (.var 3) (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))))))) (by decide +kernel),
  RE.eqvQ [a.re, a.im, x.re, x.im, b.re, b.im]
    (e1 := (.add (.mul (.add (.const 0) (.neg (.var 0))) (.add (.const 0) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.mul (.add (.const 0) (.neg (.var 1))) (.add (.const 1) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))))
    (e2 := (.add (.add (.var 3) (.neg (.var 1))) (.neg (.add (.mul (.var 2) (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))) (.mul (.var 3) (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))))))) (by decide +kernel)⟩
theorem pl_fac2 (x a : C) : Eqv (x + -a + -(x * (ofR (R.ofQ 1) + -ofR (R.ofQ 1)))) (x + -a) :=
  ⟨RE.eqvQ [x.re, x.im, a.re, a.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 0) (.add (.const 1) (.neg (.const 1)))) (.neg (.mul (.var 1) (.add (.const 0) (.neg (.const 0)))))))))
    (e2 := (.add (.var 0) (.neg (.var 2)))) (by decide +kernel),
  RE.eqvQ [x.re, x.im, a.re, a.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 0) (.add (.const 0) (.neg (.const 0)))) (.mul (.var 1) (.add (.const 1) (.neg (.const 1))))))))
    (e2 := (.add (.var 1) (.neg (.var 3)))) (by decide +kernel)⟩
theorem pl_4 (A P B C : C) : Eqv ((A * P) * (B * C)) ((A * B) * (P * C)) :=
  ⟨RE.eqvQ [A.re, A.im, P.re, P.im, B.re, B.im, C.re, C.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))) (by decide +kernel),
  RE.eqvQ [A.re, A.im, P.re, P.im, B.re, B.im, C.re, C.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))) (by decide +kernel)⟩

/-- Cancel a positive rational factor. -/
theorem zpl_polylow_re1 (v0 q : Q) (hq : Z.Lt 0 q.num) :
    Q.Eqv (v0) ((Q.inv q hq) * ((q) * (v0))) := qinv_cancel hq v0

theorem cancel_qmul {q : Q} (hq : Z.Lt 0 q.num) {x y : R} (h : R.Le (R.ofQ q * x) (R.ofQ q * y)) : R.Le x y := by
  have h2 := R.mul_le_mul_left (R.ofQ_le (qinv_nonneg hq)) h
  exact R.le_of_eqv_of_le (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const (Q.inv q hq)) (.mul (.const q) (.var 0)))
    fun v => zpl_polylow_re1 (v 0) q hq) (R.le_of_le_of_eqv h2 (RE.eqv [y]
      (e1 := .mul (.const (Q.inv q hq)) (.mul (.const q) (.var 0))) (e2 := .var 0)
      fun v => Q.eqv_symm' (qinv_cancel hq _)))

theorem qmul_pos {a b : Q} (ha : Z.Lt 0 a.num) (hb : Z.Lt 0 b.num) : Z.Lt 0 (a * b).num := by
  exact Z.mul_pos ha hb

/-- **Inside the circle**: `|w|² = R²`, `|a|² ≤ ρ² ≤ R²` give `|w − a|² ≥ (R − ρ)²`. -/
theorem dist_circ_in {w a : C} {Rq ρ : Q} (hρ : Z.Lt 0 ρ.num) (hR : Z.Lt 0 Rq.num) (hρR : R.Le (R.ofQ ρ) (R.ofQ Rq))
    (hw : R.Eqv (normSq w) (R.ofQ Rq * R.ofQ Rq)) (ha : R.Le (normSq a) (R.ofQ ρ * R.ofQ ρ)) :
    R.Le ((R.ofQ Rq + -R.ofQ ρ) * (R.ofQ Rq + -R.ofQ ρ)) (normSq (w + -a)) := by
  have hd := R.sub_nonneg hρR
  have hR0 : R.Le (R.ofQ 0) (R.ofQ Rq) := R.ofQ_le (Q.le_of_num_nonneg (Z.le_of_lt' (by assumption)))
  have hin : R.Le (R.ofQ ρ * (R.ofQ Rq * R.ofQ Rq) + -(R.ofQ Rq * (R.ofQ ρ * R.ofQ ρ)))
      (R.ofQ ρ * normSq w + -(R.ofQ Rq * normSq a)) :=
    R.add_le_add (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hw)))
      (R.neg_le_neg (R.mul_le_mul_left hR0 ha))
  have key : R.Le (R.ofQ ρ * R.ofQ Rq * ((R.ofQ Rq + -R.ofQ ρ) * (R.ofQ Rq + -R.ofQ ρ)))
      (R.ofQ ρ * R.ofQ Rq * normSq (w + -a)) := by
    refine R.le_trans ?_ (R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqvQ [(R.ofQ Rq + -R.ofQ ρ) *
      (R.ofQ ρ * normSq w + -(R.ofQ Rq * normSq a))] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) (by decide +kernel)))
      (R.add_le_add (normSq_nn _) (R.le_refl _))) (R.eqv_symm (pl_lam _ _ w a)))
    refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left hd hin)
    exact RE.eqvQ [R.ofQ Rq, R.ofQ ρ]
      (e1 := .mul (.mul (.var 1) (.var 0)) (.mul (.add (.var 0) (.neg (.var 1)))
      (.add (.var 0) (.neg (.var 1)))))
      (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.add (.mul (.var 1) (.mul (.var 0) (.var 0)))
        (.neg (.mul (.var 0) (.mul (.var 1) (.var 1))))))
      (by decide +kernel)
  exact cancel_qmul (qmul_pos hρ hR) (R.le_of_eqv_of_le (R.mul_respects (R.eqv_symm (R.ofQ_mulE _ _)) (R.eqv_refl _))
    (R.le_of_le_of_eqv key (R.mul_respects (R.ofQ_mulE _ _) (R.eqv_refl _))))

theorem prodLin_circ_low {w : C} {g2 : R} (hg : R.Le (R.ofQ 0) g2) : ∀ L : List C,
    (∀ a, a ∈ L → R.Le g2 (normSq (w + -a))) → R.Le (R.pw g2 L.length) (normSq (prodLin L w))
  | [], _ => R.le_of_le_of_eqv (R.le_refl _) (R.eqv_symm (R.eqv_trans (jc_nsofR _) (RE.eqvQ []
      (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) (by decide +kernel))))
  | a :: L, h => R.le_of_le_of_eqv (R.le_of_eqv_of_le (R.mul_comm _ _) (rmul_le2 (h a List.mem_cons_self)
      (prodLin_circ_low hg L (fun b hb => h b (List.mem_cons_of_mem _ hb))) (normSq_nn _) (R.pw_nonneg hg _)))
      (R.eqv_symm (normSq_mul _ _))

/-- `|a|² ≥ 1/(k+1)` gives apartness. -/
def apart_of_normSq {a : C} {k : Nat} (hk : R.Le (R.ofQ (invSucc k)) (normSq a)) : Apart0 a :=
  ⟨k, R.le_of_le_imp fun h => by
    have h1 : R.Le (n1 a) (R.ofQ 1) := R.le_trans h (R.ofQ_le (Q.invSucc_le_one k))
    exact R.le_trans hk (R.le_trans (normSq_le_norm_sq a) (R.le_of_le_of_eqv (R.mul_le_mul_left (n1_nonneg _) h1)
      (RE.eqvQ [n1 a] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel))))⟩

/-- The inverses of the far roots. -/
def invLB (k : Nat) : (L : List C) → (∀ a, a ∈ L → R.Le (R.ofQ (invSucc k)) (normSq a)) → List C
  | [], _ => []
  | a :: L, h => invA a (apart_of_normSq (h a List.mem_cons_self)) :: invLB k L (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem invL_length (k : Nat) : ∀ (L : List C) h, (invLB k L h).length = L.length
  | [], _ => rfl
  | _ :: L, h => by show (invLB k L _).length + 1 = L.length + 1; rw [invL_length k L]

theorem invL_forall {k : Nat} {P : C → Prop} : ∀ (L : List C) h,
    (∀ a (ha : a ∈ L) (ap : Apart0 a), P (invA a ap)) → ∀ b, b ∈ invLB k L h → P b
  | [], _, _, _, hb => absurd hb (List.not_mem_nil)
  | a :: L, h, hP, b, hb => by
    cases hb with
    | head => exact hP a List.mem_cons_self _
    | tail _ e => exact invL_forall L _ (fun a' ha' ap => hP a' (List.mem_cons_of_mem _ ha') ap) b e

/-- **Normalising the far factors**: `Π(x − a) = Π(−a) · Π(1 − x/a)`. -/
theorem prodLin_norm (k : Nat) (x : C) : ∀ (L : List C) h,
    Eqv (prodLin L x) (prodLin L (ofR (R.ofQ 0)) * prodLB (invLB k L h) x)
  | [], _ => eqv_symm (one_mul_eqv' _)
  | a :: L, h => by
    have ih := prodLin_norm k x L (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine eqv_symm (eqv_trans (pl_4 _ _ _ _) (mul_respects ?_ (eqv_symm ih)))
    exact eqv_trans (pl_fac _ _ _) (eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _)
      (add_respects (eqv_refl _) (neg_respects (mul_invA a _)))))) (pl_fac2 _ _))

/-- `‖u/a‖ ≤ q` when `|a|² ≥ c` and `2|u|² ≤ q²c`. -/
theorem zpl_polylow_re2 (v0 c : Q) :
    Q.Eqv ((c) * ((qn 2) * (v0))) ((qn 2) * ((c) * (v0))) := by pring

theorem norm_div_le {u a : C} (ap : Apart0 a) {c q : Q} (hc : Z.Lt 0 c.num) (hq : Z.Lt 0 q.num)
    (ha : R.Le (R.ofQ c) (normSq a)) (hu : R.Le (R.ofQ (qn 2) * normSq u) (R.ofQ q * R.ofQ q * R.ofQ c)) :
    R.Le (n1 (u * invA a ap)) (R.ofQ q) := by
  have hab : R.Eqv (normSq a * normSq (invA a ap)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (normSq_mul _ _)) (R.eqv_trans (normSq_respects (mul_invA a ap))
      (R.eqv_trans (jc_nsofR _) (RE.eqvQ [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) (by decide +kernel))))
  have hb := normSq_nn (invA a ap)
  have hus := normSq_nn u
  have h1 : R.Le (R.ofQ c * normSq (u * invA a ap)) (normSq u) := by
    refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (normSq_mul _ _)) (R.le_trans (R.le_of_eqv (RE.eqv
      [normSq u, normSq (invA a ap)] (e1 := .mul (.const c) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.var 0) (.mul (.const c) (.var 1))) fun v => by dsimp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; pring)) (R.le_trans (R.mul_le_mul_left hus
        (R.mul_le_mul_right_r ha hb)) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) hab)
          (RE.eqvQ [normSq u] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel))))))
  have h2 := norm_sq_le_two (u * invA a ap)
  have h3 : R.Le (R.ofQ c * (n1 (u * invA a ap) * n1 (u * invA a ap))) (R.ofQ c * (R.ofQ q * R.ofQ q)) := by
    refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.le_of_num_nonneg (Z.le_of_lt' (by assumption)))) h2) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [normSq (u * invA a ap)] (e1 := .mul (.const c) (.mul (.const (qn 2)) (.var 0)))
      (e2 := .mul (.const (qn 2)) (.mul (.const c) (.var 0))) fun v => zpl_polylow_re2 (v 0) c))
      (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) h1) (R.le_trans hu (R.le_of_eqv ?_)))
    exact RE.eqvQ [R.ofQ c, R.ofQ q]
      (e1 := .mul (.mul (.var 1) (.var 1)) (.var 0))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 1)))
      (by decide +kernel)
  exact R.le_of_sq_le_q hq (n1_nonneg _) (cancel_qmul hc h3)


/-! ## From `CxMaxPrinc` -/

section
variable {m : Nat}

/-- `l + (M − k)` is not a multiple of `M` for `l ≠ k`, `l, k < M`. -/
theorem ce_nd {l k M : Nat} (hk : k < M) (hl : l < M) (hlk : l ≠ k) : ¬ M ∣ l + (M - k) := by
  have hd' : k + (M - k) = M := TDLean.Factor.Pure.add_sub_of_le' (Nat.le_of_lt hk)
  generalize M - k = d at hd' ⊢
  refine nd_lemma ?_ ?_ ?_
  · rcases Nat.eq_zero_or_pos d with h | h
    · subst h; exact absurd (Nat.lt_of_lt_of_le hk (Nat.le_of_eq hd'.symm)) (Nat.lt_irrefl _)
    · exact Nat.lt_of_lt_of_le h (Nat.le_add_left d l)
  · exact Nat.add_lt_add_of_lt_of_le hl (Nat.le_trans (Nat.le_add_left d k) (Nat.le_of_eq hd'))
  · intro e
    exact hlk (bc_add_rc (e.trans hd'.symm))

theorem pl_normSq_ge_half (z : C) : R.Le (R.ofQ (invSucc 1) * (n1 z * n1 z)) (normSq z) :=
  R.le_of_le_of_eqv (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (norm_sq_le_two z))
    (RE.eqv [normSq z] (e1 := .mul (.const (invSucc 1)) (.mul (.const (qn 2)) (.var 0))) (e2 := .var 0) fun v => by
      show Q.Eqv (invSucc 1 * (qn 2 * v 0)) (v 0)
      generalize v 0 = u; pring)

/-- **Coefficient extraction**: `Σ_j p(Rω^j) ω^{j(M−k)} = M c_k R^k`. -/
theorem coef_extract (p : List C) (hp : p.length ≤ 2 ^ m) (r : R) {k : Nat} (hk : k < 2 ^ m) :
    Eqv (esum (fun j => peval p (ofR r * pow (ωm m) j) * pow (ωm m) ((2 ^ m - k) * j)) (2 ^ m))
      (ofR (R.ofQ (qn (2 ^ m))) * bcc (pcoef p) r k) := by
  obtain ⟨K, hK⟩ : ∃ K, 2 ^ m = K + 1 := ⟨2 ^ m - 1, (ru_sub1 _ (ru_two_pow_pos m)).symm⟩
  have e1 : ∀ j, j < 2 ^ m → Eqv (peval p (ofR r * pow (ωm m) j) * pow (ωm m) ((2 ^ m - k) * j))
      (esum (fun l => bcc (pcoef p) r l * pow (ωm m) ((l + (2 ^ m - k)) * j)) (K + 1)) := fun j _ => by
    refine eqv_trans (mul_respects (eqv_trans (peval_dsum p _ K (hK ▸ hp)) (eqv_trans (dsum_esum _ K)
      (esum_respects' (fun l _ => bc_term _ m r j l)))) (eqv_refl _)) (eqv_trans (eqv_symm (esum_mul_right _ _ _))
      (esum_respects' (fun l _ => ?_)))
    refine eqv_trans (bc_assoc2 _ _ _) (mul_respects (eqv_refl _) (eqv_trans (eqv_symm (pow_addN _ _ _)) ?_))
    rw [show (l + (2 ^ m - k)) * j = l * j + (2 ^ m - k) * j by generalize 2 ^ m - k = d; nring]
    exact eqv_refl _
  refine eqv_trans (esum_respects' e1) (eqv_trans (bc_sum_swap (K := K)
    (fun l j => pow (ωm m) ((l + (2 ^ m - k)) * j)) (bcc (pcoef p) r) _) ?_)
  refine eqv_trans (esum_single1 (F := fun l => bcc (pcoef p) r l * esum (fun j => pow (ωm m) ((l + (2 ^ m - k)) * j)) (2 ^ m))
    (l := k) (hK ▸ hk) (fun l hl hlk => eqv_trans (mul_respects (eqv_refl _)
      (dft_zero m _ (ce_nd hk (hK ▸ hl) hlk))) (mul_zero_eqv _))) ?_
  have e2 : k + (2 ^ m - k) = 2 ^ m := TDLean.Factor.Pure.add_sub_of_le' (Nat.le_of_lt hk)
  show Eqv (bcc (pcoef p) r k * esum (fun j => pow (ωm m) ((k + (2 ^ m - k)) * j)) (2 ^ m)) _
  rw [e2]
  exact eqv_trans (mul_respects (eqv_refl _) (dft_full ⟨1, (Nat.mul_one _).symm⟩)) (mul_comm _ _)

theorem normSq_ωpow (t : Nat) : R.Eqv (normSq (pow (ωm m) t)) (R.ofQ 1) :=
  R.eqv_trans (normSq_respects (pow_ee _ t)) (jc_normSq_ee _)

theorem normSq_mqM (M : Nat) (z : C) :
    R.Eqv (normSq (ofR (R.ofQ (qn M)) * z)) (R.ofQ (qn M) * R.ofQ (qn M) * normSq z) :=
  R.eqv_trans (normSq_mul _ _) (R.mul_respects (jc_nsofR _) (R.eqv_refl _))

/-- **Coefficient bound**: `|c_k R^k|² ≤ Y` when `|p(Rω^j)|² ≤ Y` on all samples. -/
theorem coef_bd (p : List C) (hp : p.length ≤ 2 ^ m) (r : R) {Y : R} (hY0 : R.Le (R.ofQ 0) Y)
    (hY : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR r * pow (ωm m) j))) Y) {k : Nat} (hk : k < 2 ^ m) :
    R.Le (normSq (bcc (pcoef p) r k)) Y := by
  have hs := ns_sum_le (z := fun j => peval p (ofR r * pow (ωm m) j) * pow (ωm m) ((2 ^ m - k) * j)) hY0 (2 ^ m) (fun j hj => R.le_of_eqv_of_le (R.eqv_trans (normSq_mul _ _)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (normSq_ωpow (m := m) _)) (RE.eqvQ [normSq (peval p (ofR r * pow (ωm m) j))]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel)))) (hY j hj))
  have h1 := R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (normSq_respects (coef_extract p hp r hk)) (normSq_mqM _ _))) hs
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ m = N + 1 := ⟨2 ^ m - 1, (ru_sub1 _ (ru_two_pow_pos m)).symm⟩
  rw [hN] at h1
  refine R.le_of_sub_nonneg (nonneg_of_mq_mul (N := N) (nonneg_of_mq_mul (N := N) (R.le_of_le_of_eqv (R.sub_nonneg h1) ?_)))
  exact RE.eqv [normSq (bcc (pcoef p) r k), Y]
    (e1 := .add (.mul (.mul (.const (qn (N + 1))) (.const (qn (N + 1)))) (.var 1))
      (.neg (.mul (.mul (.const (qn (N + 1))) (.const (qn (N + 1)))) (.var 0))))
    (e2 := .mul (.const (qn (N + 1))) (.mul (.const (qn (N + 1))) (.add (.var 1) (.neg (.var 0))))) fun vv => by show Q.Eqv ((((qn (N + 1)) * (qn (N + 1))) * (vv 1)) + (-(((qn (N + 1)) * (qn (N + 1))) * (vv 0)))) ((qn (N + 1)) * ((qn (N + 1)) * ((vv 1) + (-(vv 0))))); generalize vv 0 = v0; generalize vv 1 = v1; pring

/-- **The maximum principle**: `|p(u)|² ≤ M² max_j |p(Rω^j)|²` for `|u| ≤ R`. -/
theorem max_princ (p : List C) (hp : p.length ≤ 2 ^ m) (r : R) {Y : R} (hY0 : R.Le (R.ofQ 0) Y)
    (hY : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR r * pow (ωm m) j))) Y) {u : C}
    (hu : R.Le (normSq u) (r * r)) :
    R.Le (normSq (peval p u)) (R.ofQ (qn (2 ^ m)) * R.ofQ (qn (2 ^ m)) * Y) := by
  obtain ⟨K, hK⟩ : ∃ K, 2 ^ m = K + 1 := ⟨2 ^ m - 1, (ru_sub1 _ (ru_two_pow_pos m)).symm⟩
  have e := eqv_trans (peval_dsum p u K (hK ▸ hp)) (dsum_esum _ K)
  refine R.le_of_eqv_of_le (normSq_respects e) ?_
  rw [hK]
  refine ns_sum_le hY0 (K + 1) (fun k hk => ?_)
  have hc := coef_bd p hp r hY0 hY (k := k) (hK ▸ hk)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_pow _ _)))) ?_
  refine R.le_trans (R.mul_le_mul_left (normSq_nn _) (R.pw_mono (normSq_nn _) hu k)) (R.le_of_eqv_of_le ?_ hc)
  exact R.eqv_symm (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (normSq_pow _ _)
    (R.pw_respects (jc_nsofR _) k))))

end


/-! ## From `CxPolyLowAsm` -/

theorem pw_ofQc (q : Q) : ∀ n, R.Eqv (R.pw (R.ofQ q) n) (R.ofQ (qpw q n))
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.mul_respects (pw_ofQc q n) (R.eqv_refl _)) (R.ofQ_mulE _ _)

theorem qpw_posN {q : Q} (h : Z.Lt 0 q.num) : ∀ n, Z.Lt 0 (qpw q n).num
  | 0 => by show Z.Lt 0 (1 : Q).num; decide
  | n + 1 => qmul_pos (qpw_posN h n) h

theorem zpl_polylowasm_re1 (v0 : Q) :
    Q.Eqv ((invSucc 1) * ((qn 2) * (v0))) (v0) := by pring

theorem ofQ_sub_sq (a b : Q) : R.Eqv ((R.ofQ a + -R.ofQ b) * (R.ofQ a + -R.ofQ b)) (R.ofQ ((a + -b) * (a + -b))) :=
  RE.eqv [] (e1 := .mul (.add (.const a) (.neg (.const b))) (.add (.const a) (.neg (.const b))))
    (e2 := .const ((a + -b) * (a + -b))) fun _ => Q.eqv_refl' _

theorem ns_far_split {L' : List C} {k : Nat} (hk : ∀ a, a ∈ L' → R.Le (R.ofQ (invSucc k)) (normSq a)) (x : C) :
    R.Eqv (normSq (prodLin L' x)) (normSq (prodLin L' (ofR (R.ofQ 0))) * normSq (prodLB (invLB k L' hk) x)) :=
  R.eqv_trans (normSq_respects (prodLin_norm k x L' hk)) (normSq_mul _ _)

theorem qle_of_pos {x : Q} (h : Z.Lt 0 x.num) : Q.Le 0 x := Q.le_of_num_nonneg (Z.le_of_lt' h)

/-- **A monic polynomial off its near roots**: `(ρ²)^{|L|}|p(x)|² ≥ (δ²)^{|L|} m₀ · ½ (e^{−C}/4)²`. -/
theorem zpl_polylowasm_re2 (v0 v1 : Q) (m : Nat) :
    Q.Eqv (((qn (2 ^ m)) * (qn (2 ^ m))) * ((v0) * (v1))) ((v0) * (((qn (2 ^ m)) * (qn (2 ^ m))) * (v1))) := by pring

theorem zpl_polylowasm_re3 (v0 v1 v2 : Q) :
    Q.Eqv (((v0) * (v1)) * ((qn 2) * (v2))) (((qn 2) * (v0)) * ((v1) * (v2))) := by pring

theorem zpl_polylowasm_re4 (v0 v1 v2 v3 : Q) :
    Q.Eqv (((qn 2) * (v0)) * (((v1) * (v2)) * (v3))) ((qn 2) * ((v1) * ((v0) * ((v2) * (v3))))) := by pring

theorem poly_low {p : List C} {m K nθ mq_ k : Nat} {L L' : List C}
    (hL' : L'.length + 1 ≤ 2 ^ m) (hp : ∀ x, Eqv (peval p x) (prodLin L x * prodLin L' x))
    {R1 ρn Rs q θ c m0 : Q} (hR1 : Z.Lt 0 R1.num) (hρn : Z.Lt 0 ρn.num) (hρR : R.Le (R.ofQ ρn) (R.ofQ R1))
    (hg : Z.Lt 0 ((R1 + -ρn) * (R1 + -ρn)).num) (hRs0 : Q.Le 0 Rs) (hRsR : R.Le (R.ofQ Rs * R.ofQ Rs) (R.ofQ R1 * R.ofQ R1))
    (hc : Z.Lt 0 c.num) (hq : Z.Lt 0 q.num) (hck : R.Le (R.ofQ (invSucc k)) (R.ofQ c)) (hm0p : Z.Lt 0 m0.num)
    (hnear : ∀ a, a ∈ L → R.Le (normSq a) (R.ofQ ρn * R.ofQ ρn)) (hfar : ∀ a, a ∈ L' → R.Le (R.ofQ c) (normSq a))
    {Mb : R} (hMb0 : R.Le (R.ofQ 0) Mb) (hMb : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ R1) * pow (ωm m) j))) Mb)
    (hm0 : R.Le (R.ofQ m0) (normSq (peval p (ofR (R.ofQ 0)))))
    (hq0 : Q.Le 0 q) (hqm : R.Le (R.ofQ q + R.ofQ (invSucc mq_)) (R.ofQ 1))
    (hε : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) L'.length + -R.ofQ 1) (R.ofQ (invSucc 1)))
    (hK : 2 * K < 2 ^ m) (hθ0 : Q.Le 0 θ) (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc nθ)) (R.ofQ 1))
    (hus : R.Le (R.ofQ (qn 2) * (R.ofQ Rs * R.ofQ Rs)) (R.ofQ q * R.ofQ q * R.ofQ c))
    {lam0 : R} (hl0 : R.Le (R.ofQ 0) lam0)
    (hlam : R.Le (R.ofQ (qn 2) * (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * (R.ofQ (qn (2 ^ m)) * R.ofQ (qn (2 ^ m)) * Mb)))
      (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length * m0) * (R.exp lam0 * R.exp lam0)))
    {x : C} (hx : R.Le (n1 x) (R.ofQ θ * R.ofQ Rs))
    (hxs : R.Le (R.ofQ (qn 2) * normSq x) (R.ofQ q * R.ofQ q * R.ofQ c))
    {Plow : R} (hLx : R.Le Plow (normSq (prodLin L x))) :
    R.Le (Plow * (R.ofQ m0 * (R.ofQ (invSucc 1) *
        ((R.ofQ (invSucc 3) * R.exp (-((R.ofQ (qn 4) * (lam0 + R.ofQ 2)) * R.ofQ (qn (nθ + 1))))) *
         (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (qn 4) * (lam0 + R.ofQ 2)) * R.ofQ (qn (nθ + 1)))))))))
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
    exact R.le_trans (R.mul_le_mul_right_r (R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (R.pw_respects (ofQ_sub_sq _ _) _)
      (pw_ofQc _ _))) hlow) (normSq_nn _)) (R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (normSq_respects (hp _))
        (normSq_mul _ _))) (hMb i hi))
  -- the scaled far factor `G f` has `|G f(w_i)|² ≤ G M_b`
  have hY : ∀ i, i < 2 ^ m → R.Le (normSq (peval (pscale (ofR (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length))) (plin L'))
      (ofR (R.ofQ R1) * pow (ωm m) i))) (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length) * Mb) := fun i hi => by
    refine R.le_of_eqv_of_le (R.eqv_trans (normSq_respects (eqv_trans (peval_pscale _ _ _) (mul_respects (eqv_refl _)
      (peval_plin L' _)))) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (jc_nsofR _) (R.eqv_refl _))))
      (R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length),
        normSq (prodLin L' (ofR (R.ofQ R1) * pow (ωm m) i))]
        (e1 := .mul (.mul (.var 0) (.var 0)) (.var 1)) (e2 := .mul (.var 0) (.mul (.var 0) (.var 1))) (by decide +kernel)))
        (R.mul_le_mul_left hG0 (hGf i hi)))
  have hY0 := R.mul_nonneg hG0 hMb0
  have hlen' : (pscale (ofR (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length))) (plin L')).length ≤ 2 ^ m := by
    rw [pscale_length, plin_length]; exact hL'
  -- `|p(0)|²` against the far factor at `0`
  have h0 : R.Le (R.ofQ m0) (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * normSq (prodLin L' (ofR (R.ofQ 0)))) :=
    R.le_trans hm0 (R.le_of_eqv_of_le (R.eqv_trans (normSq_respects (hp _)) (normSq_mul _ _))
      (R.mul_le_mul_right_r (prodLin_zero_le hρ2 L hnear) (normSq_nn _)))
  have hexp1 : R.Le (R.ofQ 1) (R.exp lam0) := R.le_trans (R.le_of_eqv (RE.eqvQ [lam0] (e1 := .const 1)
    (e2 := .add (.const 1) (.const 0)) (by decide +kernel))) (R.le_trans (R.add_le_add (R.le_refl _) hl0)
      (R.one_add_le_exp hl0))
  -- the samples of the normalised far factor are at most `e^{λ₀}`
  have hs : ∀ j, j < 2 ^ m → R.Le (n1 (prodLB (invLB k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))) (R.exp lam0) := by
    intro j hj
    have hu : R.Le (normSq (ofR (R.ofQ Rs) * pow (ωm m) j)) (R.ofQ R1 * R.ofQ R1) :=
      R.le_of_eqv_of_le (ns_ωpt m _ j) hRsR
    have hmax := max_princ _ hlen' (R.ofQ R1) hY0 hY hu
    have hz := normSq_nn (prodLB (invLB k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))
    have e1 := ns_far_split hk' (ofR (R.ofQ Rs) * pow (ωm m) j)
    -- `G |f(u)|² ≤ M² M_b`
    have hGu : R.Le (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length) * normSq (prodLin L' (ofR (R.ofQ Rs) * pow (ωm m) j)))
        (R.ofQ (qn (2 ^ m)) * R.ofQ (qn (2 ^ m)) * Mb) := by
      refine cancel_qmul hgp (R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv hmax ?_))
      · exact R.eqv_trans (RE.eqvQ [R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length),
          normSq (prodLin L' (ofR (R.ofQ Rs) * pow (ωm m) j))]
          (e1 := .mul (.var 0) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1)) (by decide +kernel))
          (R.eqv_symm (R.eqv_trans (normSq_respects (eqv_trans (peval_pscale _ _ _) (mul_respects (eqv_refl _)
            (peval_plin L' _)))) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (jc_nsofR _) (R.eqv_refl _)))))
      · exact RE.eqv [R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length), Mb]
          (e1 := .mul (.mul (.const (qn (2 ^ m))) (.const (qn (2 ^ m)))) (.mul (.var 0) (.var 1)))
          (e2 := .mul (.var 0) (.mul (.mul (.const (qn (2 ^ m))) (.const (qn (2 ^ m)))) (.var 1))) fun v => zpl_polylowasm_re2 (v 0) (v 1) m
    -- `G m₀ · 2|z|² ≤ G m₀ e^{2λ₀}`
    have h2 : R.Le (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length * m0) * (R.ofQ (qn 2) *
        normSq (prodLB (invLB k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))))
        (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length * m0) * (R.exp lam0 * R.exp lam0)) := by
      refine R.le_trans ?_ hlam
      have h3 := R.mul_le_mul_left (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 2)) hG0) (R.mul_le_mul_right_r h0 hz)
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_of_eqv_of_le ?_ (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 2))
        (R.mul_le_mul_left (R.pw_nonneg hρ2 _) hGu))))
      · exact R.eqv_trans (R.mul_respects (R.eqv_symm (R.ofQ_mulE _ _)) (R.eqv_refl _))
          (RE.eqv [R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length), R.ofQ m0, normSq (prodLB (invLB k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))]
            (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (qn 2)) (.var 2)))
            (e2 := .mul (.mul (.const (qn 2)) (.var 0)) (.mul (.var 1) (.var 2))) fun v => zpl_polylowasm_re3 (v 0) (v 1) (v 2))
      · exact R.eqv_trans (RE.eqv [R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length), R.pw (R.ofQ ρn * R.ofQ ρn) L.length,
          normSq (prodLin L' (ofR (R.ofQ 0))), normSq (prodLB (invLB k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))]
          (e1 := .mul (.mul (.const (qn 2)) (.var 0)) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
          (e2 := .mul (.const (qn 2)) (.mul (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 3))))) fun v => zpl_polylowasm_re4 (v 0) (v 1) (v 2) (v 3))
          (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm e1))))
    have h4 := cancel_qmul (qmul_pos hgp hm0p) h2
    exact R.le_of_sq_le_ge1 (n1_nonneg _) hexp1 (R.le_trans (norm_sq_le_two _) h4)
  have hub : ∀ j, j < 2 ^ m → ∀ b, b ∈ invLB k L' hk' → R.Le (n1 ((ofR (R.ofQ Rs) * pow (ωm m) j) * b)) (R.ofQ q) :=
    fun j _ b hb => invL_forall (P := fun b => R.Le (n1 ((ofR (R.ofQ Rs) * pow (ωm m) j) * b)) (R.ofQ q)) L' hk'
      (fun a ha ap => norm_div_le ap hc hq (hfar a ha) (R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (ns_ωpt m _ j)) hus)) b hb
  have hxb : ∀ b, b ∈ invLB k L' hk' → R.Le (n1 (x * b)) (R.ofQ q) :=
    fun b hb => invL_forall (P := fun b => R.Le (n1 (x * b)) (R.ofQ q)) L' hk'
      (fun a ha ap => norm_div_le ap hc hq (hfar a ha) hxs) b hb
  have hε' : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) (invLB k L' hk').length + -R.ofQ 1) (R.ofQ (invSucc 1)) := by
    rw [invL_length]; exact hε
  have bl := borel_low hq0 hqm hε' hK hRs0 hθ0 hθ hub hxb hl0 hs hx
  have hb0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (qn 4) * (lam0 + R.ofQ 2)) * R.ofQ (qn (nθ + 1))))) :=
    R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 3)) (R.exp_nonneg _)
  have hbx := R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (rmul_le2 bl bl (n1_nonneg _) hb0))
    (pl_normSq_ge_half _)
  refine R.le_of_le_of_eqv (rmul_le2 hLx (rmul_le2 h0 hbx (R.le_trans (R.ofQ_le (qle_of_pos hm0p)) h0)
    (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 1)) (R.mul_nonneg hb0 hb0))) (normSq_nn _) (R.mul_nonneg (R.ofQ_le (qle_of_pos hm0p))
      (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 1)) (R.mul_nonneg hb0 hb0)))) ?_
  refine R.eqv_trans (RE.eqvQ [normSq (prodLin L x), R.pw (R.ofQ ρn * R.ofQ ρn) L.length, normSq (prodLin L' (ofR (R.ofQ 0))),
    normSq (prodLB (invLB k L' hk') x)] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 3)))) (by decide +kernel)) ?_
  exact R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (normSq_respects (hp x)) (R.eqv_trans (normSq_mul _ _)
    (R.mul_respects (R.eqv_refl _) (ns_far_split hk' x)))))


end C

end TDLean.PureReal
