/-
  TDLean.Constructive.CxPJPoint -- **W725: the Poisson–Jensen integrand, pointwise** (sharp Turing sides, part 8).

  Roots of the model `p = Π_{inner} Π_{outer} Π_{far}`: the inner and outer roots lie inside the Poisson circle
  `|u| = R₁` (Blaschke-normalised in `g`), the far ones outside; along the segment the inner roots are charged
  `log(|t − q_a| + ρ')`, the outer and far ones go through their truncated logarithms. This file writes the pointwise
  bound in terms of the Poisson polynomial `g = Σ_{B} S_K(ub)`, `B = blI(inner ++ outer) ++ invL(far)`:
  * `Cx.gLs_append`, `Cx.blI_append`, `Cx.invL_append`: the lists split;
  * `Cx.ns_one_sub_le`, `Cx.prodL_upper`: `|Π_B(1 − ub)|² ≤ ((1 + q)²)^{|B|}` for `|ub| ≤ q`;
    `Cx.gLs_upper`: hence `Re g_B(u) ≤ |B| q + η` (the inner roots' Blaschke terms are small on the segment);
  * `Cx.blI_eq`: `ā/R₁² = (1/a)·(|a|²/R₁²)`, the form of `Cx.outer_int`;
  * `Cx.sumP`, `Cx.sumP_eq`: `Re[g_{inv(outer)} − g_{blI(outer)}] = Σ_{outer} Re[S_K(t/a) − S_K(tā/R₁²)]`;
  * **`Cx.pj_pt`**: **`e^{2Z} ≤ |p(u)|²`** with `Z = S + P + Re g(u) + Σ_{outer}(…) − |inner| q − η_i − η`, from
    `e^{2S} ≤ |Π_{inner}(u − a)|²`, `e^{2P} ≤ |Π_{outer ++ far}(−b)|²` and the `Φ` bounds.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOuterInt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Splitting the lists -/

theorem cx_zero_add (a : Cx) : Eqv a (ofR (R.ofQ 0) + a) :=
  ⟨RE.eqv [a.re] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qringc,
    RE.eqv [a.im] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qringc⟩

theorem cx_add_assoc (a b c : Cx) : Eqv (a + (b + c)) ((a + b) + c) :=
  ⟨RE.eqv [a.re, b.re, c.re] (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.add (.var 0) (.var 1)) (.var 2))
      fun v => by qringc,
    RE.eqv [a.im, b.im, c.im] (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.add (.var 0) (.var 1)) (.var 2))
      fun v => by qringc⟩

theorem gLs_append (K : Nat) (u : Cx) : ∀ A B : List Cx, Eqv (gLs K (A ++ B) u) (gLs K A u + gLs K B u)
  | [], _ => cx_zero_add _
  | a :: A, B => eqv_trans (add_respects (eqv_refl _) (gLs_append K u A B)) (cx_add_assoc _ _ _)

theorem blI_append (iR : Q) : ∀ A B : List Cx, blI iR (A ++ B) = blI iR A ++ blI iR B
  | [], _ => rfl
  | a :: A, B => by
    show conj a * ofR (R.ofQ iR) :: blI iR (A ++ B) = conj a * ofR (R.ofQ iR) :: (blI iR A ++ blI iR B)
    rw [blI_append iR A B]

theorem invL_append (k : Nat) : ∀ (A B : List Cx) (h : ∀ a, a ∈ A ++ B → R.Le (R.ofQ (invSucc k)) (normSq a)),
    invL k (A ++ B) h = invL k A (fun a ha => h a (List.mem_append_left _ ha)) ++
      invL k B (fun a ha => h a (List.mem_append_right _ ha))
  | [], _, _ => rfl
  | a :: A, B, h => by
    show inv a _ :: invL k (A ++ B) _ = inv a _ :: (invL k A _ ++ invL k B _)
    rw [invL_append k A B]

/-! ## Small Blaschke factors -/

/-- `|1 − z|² ≤ (1 + q)²` for `|z|² ≤ q²`. -/
theorem ns_one_sub_le {z : Cx} {q : Q} (hq : 0 < q.num) (hz : R.Le (normSq z) (R.ofQ q * R.ofQ q)) :
    R.Le (normSq (ofR (R.ofQ 1) + -z)) (R.ofQ ((1 + q) * (1 + q))) := by
  have hre := (re_le_of_ns hq hz).1
  have h1 : R.Le (-(z.re + z.re)) (R.ofQ q + R.ofQ q) :=
    R.le_trans (R.le_of_eqv (RE.eqv [z.re] (e1 := .neg (.add (.var 0) (.var 0)))
      (e2 := .add (.neg (.var 0)) (.neg (.var 0))) fun v => by qringc))
      (R.add_le_add (R.le_trans (R.neg_le_abs _) hre) (R.le_trans (R.neg_le_abs _) hre))
  refine R.le_trans (R.le_of_eqv (RE.eqv [z.re, z.im] (e1 := .add (.mul (.add (.const 1) (.neg (.var 0)))
      (.add (.const 1) (.neg (.var 0)))) (.mul (.add (.const 0) (.neg (.var 1))) (.add (.const 0) (.neg (.var 1)))))
    (e2 := .add (.add (.const 1) (.neg (.add (.var 0) (.var 0)))) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
    fun v => by qringc)) (R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) h1) hz) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.add (.const 1) (.add (.const q) (.const q))) (.mul (.const q) (.const q)))
    (e2 := .const ((1 + q) * (1 + q))) fun v => by qringc

/-- **`|Π_B(1 − ub)|² ≤ ((1 + q)²)^{|B|}`** for `|ub| ≤ q`. -/
theorem prodL_upper {u : Cx} {q : Q} (hq : 0 < q.num) : ∀ B : List Cx,
    (∀ b, b ∈ B → R.Le (normSq (u * b)) (R.ofQ q * R.ofQ q)) →
    R.Le (normSq (prodL B u)) (R.pw (R.ofQ ((1 + q) * (1 + q))) B.length)
  | [], _ => R.le_of_eqv normSq_one
  | b :: B, h => by
    have ih := prodL_upper hq B fun c hc => h c (List.mem_cons_of_mem b hc)
    have h1 := ns_one_sub_le hq (h b List.mem_cons_self)
    show R.Le (normSq ((ofR (R.ofQ 1) + -(u * b)) * prodL B u)) (R.pw (R.ofQ ((1 + q) * (1 + q))) B.length *
      R.ofQ ((1 + q) * (1 + q)))
    refine R.le_of_eqv_of_le (normSq_mul _ _) (R.le_trans (rmul_le2 h1 ih (R.le_trans (normSq_nn _) h1) (normSq_nn _))
      (R.le_of_eqv (R.mul_comm _ _)))

/-- **`Re g_B(u) ≤ |B| q + η`** for `|ub| ≤ q`, `‖Φ − 1‖ ≤ e ≤ 1`, `(1 − e)² e^{2η} ≥ 1`. -/
theorem gLs_upper {K : Nat} {B : List Cx} {u : Cx} {e q : Q} (he : Q.Le e 1) (hq : 0 < q.num)
    (hΦ : R.Le (norm (phiL K B u + -ofR (R.ofQ 1))) (R.ofQ e)) {η : R}
    (hη : R.Le (R.ofQ 1) (R.ofQ ((1 + -e) * (1 + -e)) * R.exp (η + η)))
    (hB : ∀ b, b ∈ B → R.Le (normSq (u * b)) (R.ofQ q * R.ofQ q)) :
    R.Le (gLs K B u).re (R.ofQ (mq B.length) * R.ofQ q + η) := by
  have h1 := ns_prodL_low he hΦ
  have h2 := prodL_upper hq B hB
  -- `(1 + q)² ≤ e^{2q}`
  have hq0 : Q.Le 0 q := qle_of_pos hq
  have hqe : R.Le (R.ofQ (1 + q)) (R.exp (R.ofQ q)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + q)) (e2 := .add (.const 1) (.const q)) fun _ => Q.eqv_refl _))
      (R.one_add_le_exp (R.ofQ_le hq0))
  have h1q : R.Le (R.ofQ 0) (R.ofQ (1 + q)) := R.ofQ_le (Q.add_nonneg (by decide) hq0)
  have hsq : R.Le (R.ofQ ((1 + q) * (1 + q))) (R.exp (R.ofQ q + R.ofQ q)) :=
    R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (rmul_le2 hqe hqe (R.exp_nonneg _) h1q)
      (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))))
  have h3 : R.Le (R.pw (R.ofQ ((1 + q) * (1 + q))) B.length) (R.exp (R.ofQ (mq B.length) * (R.ofQ q + R.ofQ q))) :=
    R.le_trans (R.pw_mono (R.ofQ_le (Q.mul_nonneg (Q.add_nonneg (by decide) hq0) (Q.add_nonneg (by decide) hq0))) hsq _)
      (R.le_of_eqv (R.pw_exp _ _))
  generalize (gLs K B u).re = g at h1 ⊢
  -- `e^{2g} ≤ e^{2g}(1 − e)² e^{2η} ≤ e^{2|B|q} e^{2η}`
  have c0 : R.Le (R.ofQ 0) (R.ofQ ((1 + -e) * (1 + -e))) := R.ofQ_le (Q.mul_self_nonneg _)
  have s1 : R.Le (R.exp (g + g)) (R.exp (R.ofQ (mq B.length) * (R.ofQ q + R.ofQ q)) * R.exp (η + η)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (g + g)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qringc))
      (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) hη) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (g + g), R.exp (η + η)]
      (e1 := .mul (.var 0) (.mul (.const ((1 + -e) * (1 + -e))) (.var 1)))
      (e2 := .mul (.mul (.const ((1 + -e) * (1 + -e))) (.var 0)) (.var 1)) fun v => by qringc)) ?_
    exact R.mul_le_mul_nonneg (R.le_trans h1 (R.le_trans h2 h3)) (R.exp_nonneg _)
  have s2 := R.le_of_exp_le (R.le_of_le_of_eqv s1 (R.eqv_symm (R.exp_add _ _)))
  have s3 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) s2
  refine R.le_of_eqv_of_le (RE.eqv [g] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)
    (R.le_of_le_of_eqv s3 (RE.eqv [η] (e1 := .mul (.const (invSucc 1)) (.add (.mul (.const (mq B.length))
      (.add (.const q) (.const q))) (.add (.var 0) (.var 0))))
      (e2 := .add (.mul (.const (mq B.length)) (.const q)) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))

/-! ## The outer roots in the form of `Cx.outer_int` -/

/-- **`ā · iR = (1/a) · (|a|² iR)`**. -/
theorem blI_eq (a : Cx) (ap : Apart0 a) (iR : Q) :
    Eqv (conj a * ofR (R.ofQ iR)) (inv a ap * ofR (normSq a * R.ofQ iR)) := by
  have hI := R.mul_inv (normSq a) (normSqPB ap)
  constructor
  · show R.Eqv (a.re * R.ofQ iR + -((-a.im) * R.ofQ 0))
      ((a.re * R.inv (normSq a) (normSqPB ap)) * (normSq a * R.ofQ iR) + -((-(a.im * R.inv (normSq a) (normSqPB ap))) * R.ofQ 0))
    refine R.eqv_symm (R.eqv_trans (RE.eqv [a.re, a.im, R.inv (normSq a) (normSqPB ap), normSq a]
      (e1 := .add (.mul (.mul (.var 0) (.var 2)) (.mul (.var 3) (.const iR))) (.neg (.mul (.neg (.mul (.var 1) (.var 2))) (.const 0))))
      (e2 := .mul (.mul (.var 0) (.const iR)) (.mul (.var 3) (.var 2))) fun v => by qringc)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) hI) (RE.eqv [a.re, a.im] (e1 := .mul (.mul (.var 0) (.const iR)) (.const 1))
        (e2 := .add (.mul (.var 0) (.const iR)) (.neg (.mul (.neg (.var 1)) (.const 0)))) fun v => by qringc)))
  · show R.Eqv (a.re * R.ofQ 0 + (-a.im) * R.ofQ iR)
      ((a.re * R.inv (normSq a) (normSqPB ap)) * R.ofQ 0 + (-(a.im * R.inv (normSq a) (normSqPB ap))) * (normSq a * R.ofQ iR))
    refine R.eqv_symm (R.eqv_trans (RE.eqv [a.re, a.im, R.inv (normSq a) (normSqPB ap), normSq a]
      (e1 := .add (.mul (.mul (.var 0) (.var 2)) (.const 0)) (.mul (.neg (.mul (.var 1) (.var 2))) (.mul (.var 3) (.const iR))))
      (e2 := .mul (.mul (.neg (.var 1)) (.const iR)) (.mul (.var 3) (.var 2))) fun v => by qringc)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) hI) (RE.eqv [a.re, a.im] (e1 := .mul (.mul (.neg (.var 1)) (.const iR)) (.const 1))
        (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.neg (.var 1)) (.const iR))) fun v => by qringc)))

/-- `Σ_{a ∈ L} Re[S_K(t/a) − S_K(tā·iR)]`, over the outer roots. -/
def sumP (k K : Nat) (iR : Q) : (L : List Cx) → (∀ a, a ∈ L → R.Le (R.ofQ (invSucc k)) (normSq a)) → R → R
  | [], _, _ => R.ofQ 0
  | a :: L, h, t => (lS K (ofR t * inv a (apart_of_normSq (h a List.mem_cons_self))) +
      -lS K (ofR t * (conj a * ofR (R.ofQ iR)))).re + sumP k K iR L (fun b hb => h b (List.mem_cons_of_mem a hb)) t

/-- **`Re[g_{inv L} − g_{blI L}] = sumP`**. -/
theorem sumP_eq (k K : Nat) (iR : Q) (t : R) : ∀ (L : List Cx) (h : ∀ a, a ∈ L → R.Le (R.ofQ (invSucc k)) (normSq a)),
    R.Eqv (gLs K (invL k L h) (ofR t) + -gLs K (blI iR L) (ofR t)).re (sumP k K iR L h t)
  | [], _ => RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide
  | a :: L, h => R.eqv_trans (cx_sub4 _ _ _ _).1 (R.add_respects (R.eqv_refl _) (sumP_eq k K iR t L _))

/-! ## The pointwise bound -/

set_option maxHeartbeats 1000000 in
/-- **The Poisson–Jensen integrand**: `e^{2Z} ≤ |p(u)|²`, `u = x` real, with
  `Z = S + P + Re g_B(u) + Σ_{outer} Re[S_K(x/a) − S_K(xā iR)] − (|inner| q + η_i) − η`,
  `B = blI(inner ++ outer) ++ invL(far)`. -/
theorem pj_pt {p Li Lo Lf : List Cx} {x : R} (hp : Eqv (peval p (ofR x)) (prodLin Li (ofR x) * prodLin (Lo ++ Lf) (ofR x)))
    {k : Nat} (hX : ∀ a, a ∈ Lo ++ Lf → R.Le (R.ofQ (invSucc k)) (normSq a)) {K : Nat} {iR e ei q : Q}
    (he : Q.Le e 1) (hei : Q.Le ei 1) (hq : 0 < q.num)
    (hΦ : R.Le (norm (phiL K (invL k (Lo ++ Lf) hX) (ofR x) + -ofR (R.ofQ 1))) (R.ofQ e))
    (hΦi : R.Le (norm (phiL K (blI iR Li) (ofR x) + -ofR (R.ofQ 1))) (R.ofQ ei))
    (hqi : ∀ b, b ∈ blI iR Li → R.Le (normSq (ofR x * b)) (R.ofQ q * R.ofQ q)) {S P η ηi : R}
    (hS : R.Le (R.exp (S + S)) (normSq (prodLin Li (ofR x))))
    (hP : R.Le (R.exp (P + P)) (normSq (prodLin (Lo ++ Lf) (ofR (R.ofQ 0)))))
    (hη : R.Le (R.ofQ 1) (R.ofQ ((1 + -e) * (1 + -e)) * R.exp (η + η)))
    (hηi : R.Le (R.ofQ 1) (R.ofQ ((1 + -ei) * (1 + -ei)) * R.exp (ηi + ηi))) :
    R.Le (R.exp ((S + P + (gLs K (blI iR (Li ++ Lo) ++ invL k Lf (fun a ha => hX a (List.mem_append_right _ ha))) (ofR x)).re +
        sumP k K iR Lo (fun a ha => hX a (List.mem_append_left _ ha)) x + -(R.ofQ (mq Li.length) * R.ofQ q + ηi) + -η) +
      (S + P + (gLs K (blI iR (Li ++ Lo) ++ invL k Lf (fun a ha => hX a (List.mem_append_right _ ha))) (ofR x)).re +
        sumP k K iR Lo (fun a ha => hX a (List.mem_append_left _ ha)) x + -(R.ofQ (mq Li.length) * R.ofQ q + ηi) + -η)))
      (normSq (peval p (ofR x))) := by
  have hseg := segM_pt hp hX he hΦ hS hP hη
  refine R.le_trans (R.exp_mono (R.add_le_add ?k ?k)) hseg
  have hup := gLs_upper hei hq hΦi hηi hqi
  rw [blI_length] at hup
  -- the three splittings
  have eX : R.Eqv (gLs K (invL k (Lo ++ Lf) hX) (ofR x)).re
      ((gLs K (invL k Lo (fun a ha => hX a (List.mem_append_left _ ha))) (ofR x)).re +
        (gLs K (invL k Lf (fun a ha => hX a (List.mem_append_right _ ha))) (ofR x)).re) := by
    rw [invL_append k Lo Lf hX]; exact (gLs_append K _ _ _).1
  have eB : R.Eqv (gLs K (blI iR (Li ++ Lo) ++ invL k Lf (fun a ha => hX a (List.mem_append_right _ ha))) (ofR x)).re
      ((gLs K (blI iR Li) (ofR x)).re + (gLs K (blI iR Lo) (ofR x)).re +
        (gLs K (invL k Lf (fun a ha => hX a (List.mem_append_right _ ha))) (ofR x)).re) := by
    rw [blI_append iR Li Lo]
    exact R.eqv_trans (gLs_append K _ _ _).1 (R.add_respects (gLs_append K _ _ _).1 (R.eqv_refl _))
  have eP := sumP_eq k K iR x Lo (fun a ha => hX a (List.mem_append_left _ ha))
  have eP' : R.Eqv (sumP k K iR Lo (fun a ha => hX a (List.mem_append_left _ ha)) x)
      ((gLs K (invL k Lo (fun a ha => hX a (List.mem_append_left _ ha))) (ofR x)).re +
        -(gLs K (blI iR Lo) (ofR x)).re) := R.eqv_symm eP
  refine R.le_of_eqv_of_le (R.add_respects (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _) eB) eP')
    (R.eqv_refl _)) (R.eqv_refl _)) (R.le_of_le_of_eqv ?_ (R.add_respects (R.add_respects (R.eqv_refl _)
      (R.eqv_symm eX)) (R.eqv_refl _)))
  generalize (gLs K (blI iR Li) (ofR x)).re = gi at hup ⊢
  generalize (gLs K (blI iR Lo) (ofR x)).re = gb
  generalize (gLs K (invL k Lf _) (ofR x)).re = gf
  generalize (gLs K (invL k Lo _) (ofR x)).re = go
  generalize R.ofQ (mq Li.length) * R.ofQ q + ηi = c at hup ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [S, P, gi, gb, gf, go, c, η]
    (e1 := .add (.add (.add (.add (.add (.var 0) (.var 1)) (.add (.add (.var 2) (.var 3)) (.var 4)))
      (.add (.var 5) (.neg (.var 3)))) (.neg (.var 6))) (.neg (.var 7)))
    (e2 := .add (.add (.add (.add (.var 0) (.var 1)) (.add (.var 5) (.var 4))) (.add (.var 2) (.neg (.var 6)))) (.neg (.var 7)))
    fun v => by qringc)) ?_
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.le_trans (R.add_le_add hup (R.le_refl _)) (R.le_of_eqv (RE.eqv [c]
    (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qringc)))) (R.le_refl _)) (R.le_of_eqv ?_)
  exact RE.eqv [S, P, go, gf, η] (e1 := .add (.add (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.const 0)) (.neg (.var 4)))
    (e2 := .add (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.neg (.var 4))) fun v => by qringc

end Cx

end TDLean.Constructive
