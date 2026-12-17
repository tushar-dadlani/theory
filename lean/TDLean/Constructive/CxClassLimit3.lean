/-
  TDLean.Constructive.CxClassLimit3 -- **C2, part 3: termwise integration of product-dominated lattice
  series over a half-line** (generic), choice-free.

  For functions `φ a b : ℝ → ℂ` (`(a, b) ∈ ℤ²`), locally uniformly continuous, with the product decay

    `‖φ a b u‖ ≤ (A (|a|′+1)^{−2}) (B (|b|′+1)^{−2}) (n+1)^{−2}`   for `|u| ≥ n`

  (`|a|′ = Cx.zi a`, the Jacobi-type domination of `CxBSDTh2`), **`Cx.HInt_bzs2`**:

    `∫_0^∞ Σ_a Σ_b φ a b = Σ_a Σ_b ∫_0^∞ φ a b`,

  both sides as iterated two-sided series (`bzs`), the left one as the `tsumF` of the `tsumF`s. Two
  applications of `Cx.HInt_tsum` (`CxLineSeries`), with the bounds of the inner sums carried explicitly.
  This is the interchange behind the class-sum identity `Cls(t) = π ∫_t^∞ Θ` of C2 (`CxClassLimit4`), and
  it applies verbatim to the dual series of (Kg)'s split form.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxClassLimit2
import TDLean.Constructive.CxRSGam
import TDLean.Constructive.CxFE3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Bounds -/

theorem nn_bA (A : Nat) (a : Nat) : R.Le (R.ofQ 0) (R.ofQ (mq A) * bRp 0 a) :=
  R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)

theorem in_alg (A B : Nat) (ba bm r : R) (hba : R.Le ba (R.ofQ 1)) (hba0 : R.Le (R.ofQ 0) ba)
    (hbm : R.Le (R.ofQ 0) bm) (hr : R.Le (R.ofQ 0) r) :
    R.Le (((R.ofQ (mq A) * ba) * (R.ofQ (mq B) * bm)) * r + ((R.ofQ (mq A) * ba) * (R.ofQ (mq B) * bm)) * r)
      ((R.ofQ (mq (2 * A * B)) * bm) * r) := by
  have h := R.mul_le_mul_nonneg (pdl_alg (R.ofQ (mq A)) (R.ofQ (mq B)) ba bm hba (R.ofQ_le (ofInt_nonneg _))
    (R.ofQ_le (ofInt_nonneg _)) hbm) hr
  refine R.le_trans (R.add_le_add h h) (R.le_of_eqv ?_)
  exact RE.eqv [bm, r]
    (e1 := .add (.mul (.mul (.mul (.const (mq A)) (.const (mq B))) (.var 0)) (.var 1))
      (.mul (.mul (.mul (.const (mq A)) (.const (mq B))) (.var 0)) (.var 1)))
    (e2 := .mul (.mul (.const (mq (2 * A * B))) (.var 0)) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = z; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

section HB

variable {φ : Int → Int → R → Cx} {ω : Int → Int → Nat → Nat → Nat} (hU : ∀ a b, LocUC (φ a b) (ω a b))
  {A B : Nat}
  (hφ : ∀ a b n u, R.Le (R.ofQ (mq n)) (R.abs u) →
    R.Le (norm (φ a b u)) (((R.ofQ (mq A) * bRp 0 (zi a)) * (R.ofQ (mq B) * bRp 0 (zi b))) * r2 n))

/-- The inner paired terms `φ a m + φ a (−m−1)`. -/
abbrev hbIn (φ : Int → Int → R → Cx) (a : Int) (m : Nat) (u : R) : Cx :=
  φ a (m : Int) u + φ a (Int.negSucc m) u

include hφ in
theorem hb_tpb_in (a : Int) : TPB (hbIn φ a) (2 * A * B) 0 := fun m n u hu =>
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hφ a (m : Int) n u hu) (hφ a (Int.negSucc m) n u hu))
    (in_alg A B _ _ _ (bRp_le1 0 _) (R.rpow_nonneg _ _) (R.rpow_nonneg _ _) (R.rpow_nonneg _ _)))

/-- The moduli of the inner terms, the inner sums and the outer terms. -/
abbrev hbOmI (ω : Int → Int → Nat → Nat → Nat) (a : Int) : Nat → Nat → Nat → Nat :=
  fun m A' k => ω a (m : Int) A' (2 * k + 1) + ω a (Int.negSucc m) A' (2 * k + 1)

abbrev hbOmT (ω : Int → Int → Nat → Nat → Nat) (K : Nat) (a : Int) : Nat → Nat → Nat :=
  fun A' k => ωS (hbOmI ω a) (dμ K 0 (3 * k + 2)) A' (3 * k + 2)

abbrev hbOmO (ω : Int → Int → Nat → Nat → Nat) (K : Nat) (m : Nat) : Nat → Nat → Nat :=
  fun A' k => hbOmT ω K (m : Int) A' (2 * k + 1) + hbOmT ω K (Int.negSucc m) A' (2 * k + 1)

include hU in
theorem hb_locuc_in (a : Int) : ∀ m, LocUC (hbIn φ a m) (hbOmI ω a m) :=
  fun m => locuc_add (hU a (m : Int)) (hU a (Int.negSucc m))

theorem tin_alg (A B : Nat) (ba r bm : R) :
    R.Eqv (((R.ofQ (mq A) * ba) * (R.ofQ (mq B) * bm)) * r + ((R.ofQ (mq A) * ba) * (R.ofQ (mq B) * bm)) * r)
      (((R.ofQ (mq 2) * (R.ofQ (mq A) * ba)) * R.ofQ (mq B)) * r * bm) :=
  RE.eqv [ba, r, bm]
    (e1 := .add (.mul (.mul (.mul (.const (mq A)) (.var 0)) (.mul (.const (mq B)) (.var 2))) (.var 1))
      (.mul (.mul (.mul (.const (mq A)) (.var 0)) (.mul (.const (mq B)) (.var 2))) (.var 1)))
    (e2 := .mul (.mul (.mul (.mul (.const (mq 2)) (.mul (.const (mq A)) (.var 0))) (.const (mq B))) (.var 1)) (.var 2))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = z; generalize v 2 = w; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem tout_alg (A B : Nat) (ba r : R) :
    R.Eqv ((((R.ofQ (mq 2) * (R.ofQ (mq A) * ba)) * R.ofQ (mq B)) * r) * R.ofQ (mq (0 + 2)))
      (((R.ofQ (mq (4 * A * B)) * ba)) * r) :=
  RE.eqv [ba, r]
    (e1 := .mul (.mul (.mul (.mul (.const (mq 2)) (.mul (.const (mq A)) (.var 0))) (.const (mq B))) (.var 1))
      (.const (mq (0 + 2))))
    (e2 := .mul (.mul (.const (mq (4 * A * B))) (.var 0)) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = z; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

include hφ in
/-- `‖Σ_b φ a b u‖ ≤ 4AB (|a|′+1)^{−2} (n+1)^{−2}`. -/
theorem hb_tsum_le (a : Int) (n : Nat) (u : R) (hu : R.Le (R.ofQ (mq n)) (R.abs u)) :
    R.Le (norm (tsumF (hbIn φ a) (hb_tpb_in hφ a) u)) ((R.ofQ (mq (4 * A * B)) * bRp 0 (zi a)) * r2 n) := by
  have hc : R.Le (R.ofQ 0) (((R.ofQ (mq 2) * (R.ofQ (mq A) * bRp 0 (zi a))) * R.ofQ (mq B)) * r2 n) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (nn_bA A _)) (R.ofQ_le (ofInt_nonneg _)))
      (R.rpow_nonneg _ _)
  refine R.le_trans (dLim_norm_real (tpb_dbound (hb_tpb_in hφ a) u) hc fun m => ?_) (R.le_of_eqv (tout_alg A B _ _))
  exact R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hφ a (m : Int) n u hu)
    (hφ a (Int.negSucc m) n u hu)) (R.le_of_eqv (tin_alg A B _ _ _)))

/-- The outer paired terms. -/
abbrev hbOut (φ : Int → Int → R → Cx) {A B : Nat} (hP : ∀ a, TPB (hbIn φ a) (2 * A * B) 0) (m : Nat) (u : R) : Cx :=
  tsumF (hbIn φ (m : Int)) (hP (m : Int)) u + tsumF (hbIn φ (Int.negSucc m)) (hP (Int.negSucc m)) u

theorem tsq_alg (K : Nat) (bm r : R) :
    R.Eqv ((R.ofQ (mq K) * bm) * r + (R.ofQ (mq K) * bm) * r) ((R.ofQ (mq (2 * K)) * bm) * r) :=
  RE.eqv [bm, r] (e1 := .add (.mul (.mul (.const (mq K)) (.var 0)) (.var 1)) (.mul (.mul (.const (mq K)) (.var 0)) (.var 1)))
    (e2 := .mul (.mul (.const (mq (2 * K))) (.var 0)) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = z; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

include hφ in
theorem hb_tpb_out : TPB (hbOut φ (hb_tpb_in hφ)) (2 * (4 * A * B)) 0 := fun m n u hu =>
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hb_tsum_le hφ (m : Int) n u hu)
    (hb_tsum_le hφ (Int.negSucc m) n u hu)) (R.le_of_eqv (tsq_alg _ _ _)))

include hU in
theorem hb_locuc_out (m : Nat) : LocUC (hbOut φ (hb_tpb_in hφ) m) (hbOmO ω (2 * A * B) m) :=
  locuc_add (locuc_tsum (hb_locuc_in hU (m : Int)) (hb_tpb_in hφ (m : Int)))
    (locuc_tsum (hb_locuc_in hU (Int.negSucc m)) (hb_tpb_in hφ (Int.negSucc m)))

include hφ in
theorem hb_rdecay (a b : Int) : RDecay (φ a b) (A * B) := fun n u hu =>
  R.le_trans (hφ a b n u (abs_ge_of_ge hu)) (R.mul_le_mul_nonneg (R.le_trans (pdl_alg _ _ _ _ (bRp_le1 0 _)
    (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (R.le_trans
      (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (bRp_le1 0 _))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq A)) (.const (mq B))) (.const 1))
        (e2 := .const (mq (A * B))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt
          simp only [mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
          push_cast; iring))))
    (R.rpow_nonneg _ _))

include hφ in
/-- The integrals are product-dominated: `‖∫_0^∞ φ a b‖ ≤ (4A ·)(B ·)`. -/
theorem hb_int_dom (a b : Int) :
    R.Le (norm (HInt (φ a b) (hU a b) (hb_rdecay hφ a b)))
      ((R.ofQ (mq (4 * A)) * bRp 0 (zi a)) * (R.ofQ (mq B) * bRp 0 (zi b))) := by
  have hc := R.mul_nonneg (nn_bA A (zi a)) (nn_bA B (zi b))
  refine R.le_trans (HInt_le (hU a b) (hb_rdecay hφ a b) hc fun n u hu => hφ a b n u (abs_ge_of_ge hu))
    (R.le_of_eqv ?_)
  exact RE.eqv [bRp 0 (zi a), bRp 0 (zi b)]
    (e1 := .mul (.mul (.mul (.const (mq A)) (.var 0)) (.mul (.const (mq B)) (.var 1))) (.const (mq 4)))
    (e2 := .mul (.mul (.const (mq (4 * A))) (.var 0)) (.mul (.const (mq B)) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = z; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

include hU hφ in
/-- The inner interchange: `∫_0^∞ Σ_b φ a b = Σ_b ∫_0^∞ φ a b`. -/
theorem hb_inner (a : Int) :
    Eqv (HInt (tsumF (hbIn φ a) (hb_tpb_in hφ a)) (locuc_tsum (hb_locuc_in hU a) (hb_tpb_in hφ a))
        (rdecay_of (tdecay_tsum (hb_tpb_in hφ a))))
      (bzs (fun b => HInt (φ a b) (hU a b) (hb_rdecay hφ a b)) (pd_row (hb_int_dom hU hφ) a)) := by
  refine eqv_trans (HInt_tsum (hb_locuc_in hU a) (hb_tpb_in hφ a)) (dLim_congr _ _ fun m => ?_)
  exact HInt_add (hU a (m : Int)) (hb_rdecay hφ a (m : Int)) (hU a (Int.negSucc m)) (hb_rdecay hφ a (Int.negSucc m))
    _ _

include hU hφ in
/-- **Termwise integration of a product-dominated lattice series**:
`∫_0^∞ Σ_a Σ_b φ a b = Σ_a Σ_b ∫_0^∞ φ a b`. -/
theorem HInt_bzs2 :
    Eqv (HInt (tsumF (hbOut φ (hb_tpb_in hφ)) (hb_tpb_out hφ))
        (locuc_tsum (hb_locuc_out hU hφ) (hb_tpb_out hφ)) (rdecay_of (tdecay_tsum (hb_tpb_out hφ))))
      (bzs (fun a => bzs (fun b => HInt (φ a b) (hU a b) (hb_rdecay hφ a b)) (pd_row (hb_int_dom hU hφ) a))
        (pd_R (hb_int_dom hU hφ))) := by
  refine eqv_trans (HInt_tsum (hb_locuc_out hU hφ) (hb_tpb_out hφ)) (dLim_congr _ _ fun m => ?_)
  refine eqv_trans (HInt_add (locuc_tsum (hb_locuc_in hU (m : Int)) (hb_tpb_in hφ (m : Int)))
    (rdecay_of (tdecay_tsum (hb_tpb_in hφ (m : Int))))
    (locuc_tsum (hb_locuc_in hU (Int.negSucc m)) (hb_tpb_in hφ (Int.negSucc m)))
    (rdecay_of (tdecay_tsum (hb_tpb_in hφ (Int.negSucc m)))) _ _) ?_
  exact add_respects (hb_inner hU hφ (m : Int)) (hb_inner hU hφ (Int.negSucc m))

end HB

end Cx

/-! ## Axiom audit -/

/-- info: 'TDLean.Constructive.Cx.HInt_bzs2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.HInt_bzs2

/-- info: 'TDLean.Constructive.Cx.hb_inner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.hb_inner

/-- info: 'TDLean.Constructive.Cx.hb_int_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.hb_int_dom

/-- info: 'TDLean.Constructive.Cx.hb_tpb_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.hb_tpb_out

end TDLean.Constructive
