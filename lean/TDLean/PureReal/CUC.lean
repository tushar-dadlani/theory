/-
  TDLean.PureReal.CUC -- **H14: a calculus of uniform continuity on `[−1, 1]`, constant integrals and `∮ 1 dw = 0`, with no
  axioms at all** (the parts of `TDLean.Constructive.CxUC` the RH chain uses).

  * **Uniform continuity, with moduli as data** (`C.UC01`): constants, sums, negatives, products of bounded functions
    (`C.uc_mul`), composition of a uniformly continuous `F` on a set `D` with a path that is Lipschitz at small scales
    (`C.uc_comp`), and inverses of Lipschitz paths given with bounded inverses (`C.uc_inv_of`, from
    `1/a − 1/b = (b − a)/(ab)`, `C.inv_diff_le`).
  * **`∫₀¹ c = c`** (`C.int01_const`) and **`∮ 1 dw = 0`** (`C.circ_one_zero`), the latter as `∮ z' = 0`.

  Guards: `TDLean/Audit/PureRealWave52.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CCircle

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def ivL : CE := .add (.var 0) (.neg (.var 1))
def ivR : CE := .add (.add (.mul (.mul (.var 0) (.var 1)) (.add (.var 3) (.neg (.var 2))))
  (.mul (.var 0) (.add (.ofQ 1) (.neg (.mul (.var 3) (.var 1)))))) (.neg (.mul (.var 1) (.add (.ofQ 1) (.neg (.mul (.var 2) (.var 0))))))

theorem iv_alg (ia ib a b : C) :
    Eqv (ia + -ib) ((ia * ib) * (b + -a) + ia * (ofR (R.ofQ 1) + -(b * ib)) + -(ib * (ofR (R.ofQ 1) + -(a * ia)))) := by
  have e : Eqv (ivL.toC [ia, ib, a, b]) (ivR.toC [ia, ib, a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def linL : CE := .add (.add (.mul (.var 0) (.add (.var 1) (.var 2))) (.neg (.mul (.var 0) (.var 1)))) (.neg (.mul (.var 0) (.var 2)))

theorem lin_alg (c x h : C) : Eqv (c * (x + h) + -(c * x) + -(c * h)) (ofR (R.ofQ 0)) := by
  have e : Eqv (linL.toC [c, x, h]) ((CE.ofQ 0).toC [c, x, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem id_alg (z h : C) : Eqv (z + h + -z + -(ofR (R.ofQ 1) * h)) (ofR (R.ofQ 0)) := by
  have e : Eqv (remIdL.toC [z, h]) ((CE.ofQ 0).toC [z, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def c10L : CE := .add (.mul (.var 0) (.ofQ 1)) (.neg (.mul (.var 0) (.ofQ 0)))

theorem c10_alg (c : C) : Eqv (c * ofR (R.ofQ 1) + -(c * ofR (R.ofQ 0))) c := by
  have e : Eqv (c10L.toC [c]) ((CE.var 0).toC [c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def iv0L : CE := .add (.add (.var 0) (.mul (.var 1) (.add (.ofQ 1) (.neg (.var 2))))) (.neg (.mul (.var 3) (.add (.ofQ 1) (.neg (.var 4)))))
def iv0R : CE := .add (.var 0) (.add (.mul (.var 1) (.add (.ofQ 1) (.neg (.var 2)))) (.neg (.mul (.var 3) (.add (.ofQ 1) (.neg (.var 4))))))

theorem n1_zero_le (k : Nat) {E : C} (h : Eqv E (ofR (R.ofQ 0))) : R.Le (n1 E) (R.ofQ (invSucc k)) :=
  R.le_trans (R.le_of_eqv (n1_zero_eqv h)) (R.ofQ_le (Q.invSucc_nonneg k))

/-! ### Uniform continuity -/

theorem uc_const (c : C) : UC01 (fun _ => c) (fun _ => 0) :=
  fun k _ _ _ _ _ => n1_zero_le k (sub_self_zero c)

theorem uc_add {g1 g2 : R → C} {ω1 ω2 : Nat → Nat} (h1 : UC01 g1 ω1) (h2 : UC01 g2 ω2) :
    UC01 (fun t => g1 t + g2 t) (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) := by
  intro k s t hs ht hst
  have e1 := h1 (2 * k + 1) s t hs ht (R.le_trans hst (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _))))
  have e2 := h2 (2 * k + 1) s t hs ht (R.le_trans hst (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))
  exact R.le_of_eqv_of_le (n1_respects (add2_alg _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add e1 e2) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.invSucc_double k))))))

theorem uc_neg {g : R → C} {ω : Nat → Nat} (h : UC01 g ω) : UC01 (fun t => -g t) ω :=
  fun k s t hs ht hst => R.le_of_eqv_of_le (R.eqv_trans (n1_respects (neg2_alg _ _)) (n1_neg _)) (h k s t hs ht hst)

/-- **Products of bounded uniformly continuous functions.** -/
theorem uc_mul {g1 g2 : R → C} {ω1 ω2 : Nat → Nat} {B1 B2 : Nat} (h1 : UC01 g1 ω1) (h2 : UC01 g2 ω2)
    (hB1 : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (g1 t)) (R.ofQ (qn B1)))
    (hB2 : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (g2 t)) (R.ofQ (qn B2))) :
    UC01 (fun t => g1 t * g2 t) (fun k => ω1 (B2 * (2 * k + 1 + 1)) + ω2 (B1 * (2 * k + 1 + 1))) := by
  intro k s t hs ht hst
  have e1 := h1 _ s t hs ht (R.le_trans hst (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _))))
  have e2 := h2 _ s t hs ht (R.le_trans hst (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))
  have T1 := R.le_trans (n1_mul_le_ofQ e1) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) (hB2 s hs))
    (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _))
      (Q.ofNat_mul_invSucc_le (Nat.le_succ _))))))
  have T2 := R.le_trans (n1_mul_le_ofQ (hB1 t ht)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) e2)
    (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))))
  exact R.le_of_eqv_of_le (n1_respects (uci_alg _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add T1 T2) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.invSucc_double k))))))

/-- A path is **Lipschitz at small scales**: `n1 (p s − p t) ≤ L |s − t|` for `|s − t| ≤ 1/(δ₀+1)`. -/
def LipP (p : R → C) (δ0 L : Nat) : Prop :=
  ∀ s t, R.Le (R.abs s) (R.ofQ (qn 1)) → R.Le (R.abs t) (R.ofQ (qn 1)) →
    R.Le (R.abs (s + -t)) (R.ofQ (invSucc δ0)) → R.Le (n1 (p s + -p t)) (R.ofQ (qn L) * R.abs (s + -t))

/-- **Composition** of a uniformly continuous `F` on `D` with a Lipschitz path in `D`. -/
theorem uc_comp {D : C → Prop} {F : C → C} {p : R → C} {ωF : Nat → Nat} {δ0 L : Nat}
    (hF : ∀ k z w, D z → D w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωF k))) → R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
    (hp : LipP p δ0 L) (hmem : ∀ t, D (p t)) : UC01 (fun t => F (p t)) (fun k => δ0 + L * (ωF k + 1)) := by
  intro k s t hs ht hst
  have h1 := R.le_trans hst (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _)))
  have h2 := R.le_trans hst (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _)))
  exact hF k _ _ (hmem s) (hmem t) (R.le_trans (hp s t hs ht h1) (small_mul h2))

theorem R.abs_sub_comm' (s t : R) : R.Eqv (R.abs (t + -s)) (R.abs (s + -t)) :=
  R.eqv_trans (R.abs_respects (RE.eqv [s, t] (e1 := .add (.var 1) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.neg (.var 1))))
    fun v => by
      show Q.Eqv (v 1 + -v 0) (-(v 0 + -v 1))
      generalize v 0 = a; generalize v 1 = b; pring)) (R.abs_neg_eqv _)

/-- `n1 (1/a − 1/b) ≤ n1 (1/a · 1/b) · n1 (b − a)`. -/
theorem inv_diff_le {a b ia ib : C} {P : Nat} (ha : Eqv (a * ia) (ofR (R.ofQ 1))) (hb : Eqv (b * ib) (ofR (R.ofQ 1)))
    (hP : R.Le (n1 (ia * ib)) (R.ofQ (qn P))) : R.Le (n1 (ia + -ib)) (R.ofQ (qn P) * n1 (b + -a)) := by
  have z1 : Eqv (ofR (R.ofQ 1) + -(b * ib)) (ofR (R.ofQ 0)) := eqv_trans (add_respects (eqv_refl _) (neg_respects hb)) (sub_self_zero _)
  have z2 : Eqv (ofR (R.ofQ 1) + -(a * ia)) (ofR (R.ofQ 0)) := eqv_trans (add_respects (eqv_refl _) (neg_respects ha)) (sub_self_zero _)
  have e : Eqv (ia * (ofR (R.ofQ 1) + -(b * ib)) + -(ib * (ofR (R.ofQ 1) + -(a * ia)))) (ofR (R.ofQ 0)) := by
    refine eqv_trans (add_respects (mul_respects (eqv_refl _) z1) (neg_respects (mul_respects (eqv_refl _) z2))) ?_
    have e' : Eqv ((CE.add (.mul (.var 0) (.ofQ 0)) (.neg (.mul (.var 1) (.ofQ 0)))).toC [ia, ib]) ((CE.ofQ 0).toC [ia, ib]) :=
      CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact e'
  have assoc : Eqv ((ia * ib) * (b + -a) + ia * (ofR (R.ofQ 1) + -(b * ib)) + -(ib * (ofR (R.ofQ 1) + -(a * ia))))
      ((ia * ib) * (b + -a) + (ia * (ofR (R.ofQ 1) + -(b * ib)) + -(ib * (ofR (R.ofQ 1) + -(a * ia))))) := by
    have e' : Eqv (iv0L.toC [(ia * ib) * (b + -a), ia, b * ib, ib, a * ia]) (iv0R.toC [(ia * ib) * (b + -a), ia, b * ib, ib, a * ia]) :=
      CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact e'
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans (iv_alg ia ib a b) assoc))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (n1_mul_le_ofQ hP) (R.le_of_eqv (n1_zero_eqv e)))
      (R.le_of_eqv (add_zero_r _))))

/-- **Inverses** of a Lipschitz path, given with inverses bounded by `P`. -/
theorem uc_inv_of {p ip : R → C} {δ0 L P : Nat} (hp : LipP p δ0 L) (hi : ∀ t, Eqv (p t * ip t) (ofR (R.ofQ 1)))
    (hB : ∀ t, R.Le (n1 (ip t)) (R.ofQ (qn P))) : UC01 ip (fun k => δ0 + P * P * L * (k + 1)) := by
  intro k s t hs ht hst
  have h1 := R.le_trans hst (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _)))
  have h2 := R.le_trans hst (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _)))
  have hL : R.Le (n1 (p t + -p s)) (R.ofQ (qn L) * R.abs (s + -t)) :=
    R.le_of_le_of_eqv (hp t s ht hs (R.le_of_eqv_of_le (R.abs_sub_comm' s t) h1)) (R.mul_respects (R.eqv_refl _) (R.abs_sub_comm' s t))
  have hP : R.Le (n1 (ip s * ip t)) (R.ofQ (qn (P * P))) :=
    R.le_trans (n1_mul_le_ofQ (hB s)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (hB t)) (R.le_of_eqv (qn_mul_eqv _ _)))
  have hD := inv_diff_le (hi s) (hi t) hP
  generalize R.abs (s + -t) = a at hL h2
  refine R.le_trans hD (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hL) ?_)
  refine R.le_of_eqv_of_le (RE.eqv [a] (e1 := .mul (.const (qn (P * P))) (.mul (.const (qn L)) (.var 0)))
    (e2 := .mul (.const (qn (P * P * L))) (.var 0)) fun v => by
      show Q.Eqv (qn (P * P) * (qn L * v 0)) (qn (P * P * L) * v 0)
      generalize v 0 = x; pring) (small_mul h2)

/-! ### Constant integrals -/

/-- **`∫₀¹ c = c`.** -/
theorem int01_const (c : C) {ω : Nat → Nat} (h : UC01 (fun _ => c) ω) : Eqv (int01 (fun _ => c) h) c := by
  have hd : HasDerivR (fun t => c * ofR t) (fun _ => c) (fun _ => 0) := by
    intro k x h' _ _ _
    exact R.le_trans (R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects (add_respects
      (mul_respects (eqv_refl _) (ofR_add_c x h')) (eqv_refl _)) (eqv_refl _)) (lin_alg _ _ _))))
      (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg k)) (R.abs_nonneg _))
  exact eqv_trans (int01_ftc h hd (fun hxy => mul_respects (eqv_refl _) (ofR_respects hxy))) (c10_alg c)

/-- `z ↦ z` has derivative `1` on every set. -/
theorem id_hasDerivOnD (D : C → Prop) : HasDerivOnD D (fun z _ => z) (fun _ _ => ofR (R.ofQ 1)) (fun _ => 0) :=
  fun k z h _ _ _ => R.le_trans (R.le_of_eqv (n1_zero_eqv (id_alg z h))) (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg k)) (n1_nonneg _))

/-- **`∮ 1 dw = 0`.** -/
theorem circ_one_zero {D : C → Prop} (hDe : ∀ {a b : C}, Eqv a b → D a → D b) {Br : Nat}
    {z0 : C} {r : R} (hr : R.Le (R.abs r) (R.ofQ (qn Br))) (hmem : ∀ t, D (cpath z0 r t))
    {ω : Nat → Nat} (hg : UC01 (circG (fun _ => ofR (R.ofQ 1)) z0 r) ω) :
    Eqv (circ (fun _ => ofR (R.ofQ 1)) z0 r hg) (ofR (R.ofQ 0)) :=
  circ_deriv_zero (BG := 1) hDe (id_hasDerivOnD D) (fun h => h) hr hmem (fun _ => R.le_of_eqv n1_ofR_one) hg

end C

end TDLean.PureReal
