/-
  TDLean.Constructive.CxResid4 -- **the residue of `e^{cz}/z⁴` at `0`** (Move 7, stage 2, the bridge, part 2; W820).

  * `Cx.rs_head`: `Σ aₙ zⁿ = a₀ + z Σ aₙ₊₁ zⁿ` (coefficients of `exp` type), from the shift `Cx.rs_shift1`;
  * `Cx.rs_exp3`: `e^{w} = 1 + w(1 + w(½ + w S₃(w)))` with `S₃(w) = Σ wⁿ/(n+3)!` entire (`Cx.rsS3Ent`), `S₃(0) = 1/6`;
  * **`Cx.resid4`**: for a rectangle `r` containing `0` with a rational margin, `K = kern 0 0 (E₀+1)` (`= 1/z` on `∂r`)
    and any `c`, **`∮_{∂r} e^{cz} K⁴ = 2πi c³/6`**: on the boundary `e^{cz}K⁴ = K⁴ + cK³ + (c²/2)K² + c³S₃(cz)K`; the first
    three integrate to `0` (`Cx.rint_K4`, `rint_K3`, `rint_K2`) and the last is `2πi c³ S₃(0)` (`Cx.rect_cif`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRectExact
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-- `cering` with Mathlib's `ring` as the closer (the `iring` version exhausts memory here). -/
macro "ceringR" : tactic =>
  `(tactic| (simp only [CE.ri, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring))

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Peeling off the constant term -/

/-- The tail `(a₁, a₂, …)`. -/
abbrev rstl (a : Nat → Cx) (n : Nat) : Cx := a (n + 1)

/-- The shift `(0, a₀, a₁, …)`. -/
def rssh1 (a : Nat → Cx) : Nat → Cx
  | 0 => ofR (R.ofQ 0)
  | n + 1 => a n

/-- The head `(a₀, 0, 0, …)`. -/
def rshd (a : Nat → Cx) : Nat → Cx
  | 0 => a 0
  | _ + 1 => ofR (R.ofQ 0)

theorem tm1_succ_le (n : Nat) : Q.Le (tm (mq 1) (n + 1)) (tm (mq 1) n) := by
  show Q.Le (tm (mq 1) n * mq 1 * invSucc n) _
  have h := tm_nonneg 1 n
  generalize tm (mq 1) n = T at h ⊢
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (T * mq 1 * invSucc n) (T * invSucc n) by
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)) ?_
  refine Q.le_trans (Q.mul_le_mul_left' h (invSucc_le_one n)) (Q.le_of_eqv ?_)
  unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem expC_rstl {a : Nat → Cx} {A : Nat} (hA : ExpCoeffs a A) : ExpCoeffs (rstl a) A := fun n =>
  R.le_trans (hA (n + 1)) (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _) (tm1_succ_le n)))

theorem zero_coef_bd (A n : Nat) : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq A * tm (mq 1) n)) :=
  R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _))) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (tm_nonneg 1 _)))

theorem expC_rssh1 {a : Nat → Cx} {A : Nat} (hA : ExpCoeffs a A) : ExpCoeffs (rssh1 (rstl a)) A
  | 0 => zero_coef_bd A 0
  | n + 1 => hA (n + 1)

theorem expC_rshd {a : Nat → Cx} {A : Nat} (hA : ExpCoeffs a A) : ExpCoeffs (rshd a) A
  | 0 => hA 0
  | n + 1 => zero_coef_bd A (n + 1)

theorem rs1_base_alg (z a : Cx) :
    Eqv (ofR (R.ofQ 0) * ofR (R.ofQ 1) + a * (ofR (R.ofQ 1) * z)) (z * (a * ofR (R.ofQ 1))) :=
  CE.eqv [z, a] (e1 := .add (.mul (.const 0) (.const 1)) (.mul (.var 1) (.mul (.const 1) (.var 0))))
    (e2 := .mul (.var 0) (.mul (.var 1) (.const 1))) (fun v => by ceringR) (fun v => by ceringR)

theorem rs1_step_alg (z S a P : Cx) : Eqv (z * S + a * (P * z)) (z * (S + a * P)) :=
  CE.eqv [z, S, a, P] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 3) (.var 0))))
    (e2 := .mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3)))) (fun v => by ceringR) (fun v => by ceringR)

theorem psumN_rssh1 (a : Nat → Cx) (z : Cx) : ∀ N, Eqv (psumN (rssh1 a) z (N + 1)) (z * psumN a z N)
  | 0 => rs1_base_alg z (a 0)
  | N + 1 => eqv_trans (add_respects (psumN_rssh1 a z N) (eqv_refl _)) (rs1_step_alg _ _ _ _)

/-- **`z Σ aₙ zⁿ = Σ (sh1 a)ₙ zⁿ`.** -/
theorem rs_shift1 {a : Nat → Cx} {A B : Nat} (hA : ExpCoeffs a A) (hB : ExpCoeffs (rssh1 a) B) (z : Cx) :
    Eqv (z * psum a A hA z) (psum (rssh1 a) B hB z) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := cxM z * 2 + 2) fun k => ?_)
  have e1 := psum_spec hA z k (psumμ A (cxM z) k + psumμ B (cxM z) k) (Nat.le_add_right _ _)
  have e2 := psum_spec hB z k (psumμ A (cxM z) k + psumμ B (cxM z) k + 1)
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hid := psumN_rssh1 a z (psumμ A (cxM z) k + psumμ B (cxM z) k)
  have hz := norm_le_cxM z
  generalize psumN a z (psumμ A (cxM z) k + psumμ B (cxM z) k) = Sa at e1 hid
  generalize psumN (rssh1 a) z (psumμ A (cxM z) k + psumμ B (cxM z) k + 1) = Sb at e2 hid
  generalize psum a A hA z = Pa at e1 ⊢
  generalize psum (rssh1 a) B hB z = Pb at e2 ⊢
  refine R.le_of_eqv_of_le (norm_respects (shift2_err_alg z Sa Pa Sb Pb hid)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _)
      (rmul_le2 hz e1 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))) e2) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (cxM z))) (.const (invSucc k + invSucc k)))
    (.const (invSucc k + invSucc k))) (e2 := .add (.const 0) (.const (ofInt ((cxM z * 2 + 2 : Nat) : Int) * invSucc k)))
    fun v => by qrc

theorem psumN_rshd (a : Nat → Cx) (z : Cx) : ∀ N, Eqv (psumN (rshd a) z N) (a 0)
  | 0 => mul_one_eqv _
  | N + 1 => by
      show Eqv (psumN (rshd a) z N + ofR (R.ofQ 0) * pow z (N + 1)) _
      exact eqv_trans (add_respects (eqv_refl _) (zero_mul_eqv _)) (eqv_trans (eqv_symm (add_zero' _)) (psumN_rshd a z N))

theorem rs_coef (a : Nat → Cx) : ∀ n, Eqv (rshd a n + rssh1 (rstl a) n) (a n)
  | 0 => eqv_symm (add_zero' _)
  | _ + 1 => zero_add' _

/-- **`Σ aₙ zⁿ = a₀ + z Σ aₙ₊₁ zⁿ`.** -/
theorem rs_head {a : Nat → Cx} {A : Nat} (hA : ExpCoeffs a A) (z : Cx) :
    Eqv (psum a A hA z) (a 0 + z * psum (rstl a) A (expC_rstl hA) z) := by
  have h1 := psum_coeff hA (expC_add (expC_rshd hA) (expC_rssh1 hA)) (fun n => eqv_symm (rs_coef a n)) z
  have h2 := psum_add (expC_rshd hA) (expC_rssh1 hA) z
  have h3 : Eqv (psum (rshd a) A (expC_rshd hA) z) (a 0) := CauchySeq.lim_const _ (psumN_rshd a z)
  have h4 := rs_shift1 (expC_rstl hA) (expC_rssh1 hA) z
  exact eqv_trans h1 (eqv_trans h2 (add_respects h3 (eqv_symm h4)))

/-! ## `e^{w} = 1 + w(1 + w(½ + w S₃(w)))` -/

/-- `S₃(w) = Σ wⁿ/(n+3)!`. -/
abbrev rsS3c : Nat → Cx := rstl (rstl (rstl ecoef))

theorem rsS3_exp : ExpCoeffs rsS3c 1 := expC_rstl (expC_rstl (expC_rstl ecoef_exp))

def rsS3 (w : Cx) : Cx := psum rsS3c 1 rsS3_exp w

def rsS3Ent : Ent rsS3 (psum (dCoeffs rsS3c) 1 (dCoeffs_exp rsS3_exp)) := psumEnt rsS3_exp

theorem rs_exp3 (w : Cx) :
    Eqv (exp w) (ecoef 0 + w * (ecoef 1 + w * (ecoef 2 + w * rsS3 w))) := by
  have h0 := rs_head ecoef_exp w
  have h1 := rs_head (expC_rstl ecoef_exp) w
  have h2 := rs_head (expC_rstl (expC_rstl ecoef_exp)) w
  refine eqv_trans (exp_eqv_expS w) (eqv_trans h0 (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (eqv_trans h1 (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans h2 ?_)))))))
  exact add_respects (eqv_refl _) (mul_respects (eqv_refl _) (psum_coeff _ _ (fun _ => eqv_refl _) w))

theorem rsS3_zero : Eqv (rsS3 (ofR (R.ofQ 0))) (rsS3c 0) := psum_at_zero rsS3_exp

/-! ## The residue -/

/-- `e^{cz}K⁴ = K⁴ + cK³ + (c²/2)K² + c³S₃(cz)K` where `zK = 1`. -/
theorem res_pt_alg (z K c e0 e1 e2 S : Cx) :
    Eqv ((e0 + (c * z) * (e1 + (c * z) * (e2 + (c * z) * S))) * (K * K * K * K))
      (e0 * (K * K * K * K) + (c * e1) * ((z * K) * (K * K * K)) + (c * c * e2) * ((z * K) * (z * K) * (K * K)) +
        (c * c * c) * ((z * K) * (z * K) * (z * K) * (S * K))) :=
  CE.eqv [z, K, c, e0, e1, e2, S]
    (e1 := .mul (.add (.var 3) (.mul (.mul (.var 2) (.var 0)) (.add (.var 4) (.mul (.mul (.var 2) (.var 0))
      (.add (.var 5) (.mul (.mul (.var 2) (.var 0)) (.var 6))))))) (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)))
    (e2 := .add (.add (.add (.mul (.var 3) (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)))
      (.mul (.mul (.var 2) (.var 4)) (.mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 1) (.var 1)) (.var 1)))))
      (.mul (.mul (.mul (.var 2) (.var 2)) (.var 5)) (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
        (.mul (.var 1) (.var 1)))))
      (.mul (.mul (.mul (.var 2) (.var 2)) (.var 2)) (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
        (.mul (.var 0) (.var 1))) (.mul (.var 6) (.var 1)))))
    (fun v => by ceringR) (fun v => by ceringR)

theorem res_one_alg (K c e1 e2 S X : Cx) (hX : Eqv X (ofR (R.ofQ 1))) :
    Eqv (ecoef 0 * (K * K * K * K) + (c * e1) * (X * (K * K * K)) + (c * c * e2) * (X * X * (K * K)) +
        (c * c * c) * (X * X * X * (S * K)))
      (K * K * K * K + (c * e1) * (K * K * K) + (c * c * e2) * (K * K) + (c * c * c) * (S * K)) := by
  have e : Eqv (ecoef 0 * (K * K * K * K) + (c * e1) * (ofR (R.ofQ 1) * (K * K * K)) +
        (c * c * e2) * (ofR (R.ofQ 1) * ofR (R.ofQ 1) * (K * K)) +
        (c * c * c) * (ofR (R.ofQ 1) * ofR (R.ofQ 1) * ofR (R.ofQ 1) * (S * K)))
      (K * K * K * K + (c * e1) * (K * K * K) + (c * c * e2) * (K * K) + (c * c * c) * (S * K)) :=
    CE.eqv [K, c, e1, e2, S]
      (e1 := .add (.add (.add (.mul (.const 1) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)))
        (.mul (.mul (.var 1) (.var 2)) (.mul (.const 1) (.mul (.mul (.var 0) (.var 0)) (.var 0)))))
        (.mul (.mul (.mul (.var 1) (.var 1)) (.var 3)) (.mul (.mul (.const 1) (.const 1)) (.mul (.var 0) (.var 0)))))
        (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.mul (.mul (.mul (.const 1) (.const 1)) (.const 1)) (.mul (.var 4) (.var 0)))))
      (e2 := .add (.add (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))
        (.mul (.mul (.var 1) (.var 2)) (.mul (.mul (.var 0) (.var 0)) (.var 0))))
        (.mul (.mul (.mul (.var 1) (.var 1)) (.var 3)) (.mul (.var 0) (.var 0))))
        (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.mul (.var 4) (.var 0))))
      (fun v => by ceringR) (fun v => by ceringR)
  refine eqv_trans ?_ e
  exact add_respects (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects hX (eqv_refl _))))
    (mul_respects (eqv_refl _) (mul_respects (mul_respects hX hX) (eqv_refl _))))
    (mul_respects (eqv_refl _) (mul_respects (mul_respects (mul_respects hX hX) hX) (eqv_refl _)))

section Res
variable {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {E0 : Nat}
  (hx1 : Q.Lt r.x1 (0 + -invSucc E0)) (hx2 : Q.Lt (0 + invSucc E0) r.x2)
  (hy1 : Q.Lt r.y1 (0 + -invSucc E0)) (hy2 : Q.Lt (0 + invSucc E0) r.y2)

theorem norm_ofR0 : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq 0)) := R.le_of_eqv (norm_zero_eqv (eqv_refl _))

/-- `S₃(c z)` as an entire function of `z`. -/
abbrev rsF (c : Cx) (z : Cx) : Cx := rsS3 (c * z + ofR (R.ofQ 0))

theorem res_fin_alg (c e1 e2 S0 Z4 Z3 Z2 : Cx) (h4 : Eqv Z4 (ofR (R.ofQ 0))) (h3 : Eqv Z3 (ofR (R.ofQ 0)))
    (h2 : Eqv Z2 (ofR (R.ofQ 0))) :
    Eqv (Z4 + (c * e1) * Z3 + (c * c * e2) * Z2 + (c * c * c) * (c2pi * S0)) (c2pi * (c * c * c * S0)) := by
  refine eqv_trans (add_respects (add_respects (add_respects h4 (mul_respects (eqv_refl _) h3)) (mul_respects (eqv_refl _) h2))
    (eqv_refl _)) ?_
  exact CE.eqv [c, e1, e2, S0, c2pi] (e1 := .add (.add (.add (.const 0) (.mul (.mul (.var 0) (.var 1)) (.const 0)))
      (.mul (.mul (.mul (.var 0) (.var 0)) (.var 2)) (.const 0))) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0))
      (.mul (.var 4) (.var 3))))
    (e2 := .mul (.var 4) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 3))) (fun v => by ceringR) (fun v => by ceringR)

include hM hM1 hx1 hx2 hy1 hy2 in
/-- **`∮_{∂r} e^{cz} K⁴ = 2πi c³/6`** (`K = 1/z` on `∂r`, `0` inside `r`). -/
theorem resid4 (c : Cx) {Bc : Nat} (hc : R.Le (norm c) (R.ofQ (mq Bc))) {ω : Nat → Nat}
    (hU : UCS r.In (fun z => exp (c * z) * (rxKK E0 z * rxKK E0 z * rxKK E0 z * rxKK E0 z)) ω) :
    Eqv (rint (fun z => exp (c * z) * (rxKK E0 z * rxKK E0 z * rxKK E0 z * rxKK E0 z)) r hU hM)
      (c2pi * (c * c * c * rsS3c 0)) := by
  have hF := (rsS3Ent.affine c (ofR (R.ofQ 0)) hc norm_ofR0).holo hM
  have uK : UCS r.In (rxKK E0) _ := (kern_ucs 0 0 (E0 + 1) (rxBB M)).mono fun z hz => rxin_box hM hz
  have bK : ∀ z, r.In z → R.Le (norm (rxKK E0 z)) (R.ofQ (mq (rxBK E0 (rxBB M)))) := fun z hz => rxK_bd (rxin_box hM hz)
  have uK2 := ucs_mul uK uK bK bK
  have uK3 := ucs_mul uK2 uK (fun z hz => bd_mul (bK z hz) (bK z hz)) bK
  have uK4 := ucs_mul uK3 uK (fun z hz => bd_mul (bd_mul (bK z hz) (bK z hz)) (bK z hz)) bK
  have uFK := ucs_mul hF.uF uK (fun z hz => hF.bF z hz) bK
  have uA := ucs_add (ucs_add (ucs_add uK4 (ucs_cmulC (c * ecoef 1) uK3)) (ucs_cmulC (c * c * ecoef 2) uK2))
    (ucs_cmulC (c * c * c) uFK)
  -- the boundary identity
  have pt : ∀ z, rxFB E0 (rxBB M) z →
      Eqv (exp (c * z) * (rxKK E0 z * rxKK E0 z * rxKK E0 z * rxKK E0 z))
        (rxKK E0 z * rxKK E0 z * rxKK E0 z * rxKK E0 z + (c * ecoef 1) * (rxKK E0 z * rxKK E0 z * rxKK E0 z) +
          (c * c * ecoef 2) * (rxKK E0 z * rxKK E0 z) + (c * c * c) * (rsF c z * rxKK E0 z)) := by
    intro z hz
    have eS : Eqv (rsS3 (c * z)) (rsF c z) := rsS3Ent.eF (CE.eqv [c, z] (e1 := .mul (.var 0) (.var 1))
      (e2 := .add (.mul (.var 0) (.var 1)) (.const 0)) (fun v => by ceringR) (fun v => by ceringR))
    refine eqv_trans (mul_respects (rs_exp3 (c * z)) (eqv_refl _)) (eqv_trans (res_pt_alg _ _ _ _ _ _ _) ?_)
    refine eqv_trans (res_one_alg _ _ _ _ _ _ (rxKK_mul hz)) ?_
    exact add_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects eS (eqv_refl _)))
  have bdry : ∀ z, r.In z → Far 0 0 E0 z → rxFB E0 (rxBB M) z := fun z hz hf => ⟨hf, rxin_box hM hz⟩
  refine eqv_trans (rint_congr_bd _ uA hM hM ?_ ?_) ?_
  · intro y t hy
    rcases hy with rfl | rfl
    · exact pt _ (bdry _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) (Or.inr (far_re_le (R.ofQ_le (Q.le_of_lt hy1)))))
    · exact pt _ (bdry _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) (Or.inr (far_re_ge (R.ofQ_le (Q.le_of_lt hy2)))))
  · intro x t hx
    rcases hx with rfl | rfl
    · exact pt _ (bdry _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t) (Or.inl (far_re_le (R.ofQ_le (Q.le_of_lt hx1)))))
    · exact pt _ (bdry _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t) (Or.inl (far_re_ge (R.ofQ_le (Q.le_of_lt hx2)))))
  -- split the integral
  have s1 := rint_add (ucs_add (ucs_add uK4 (ucs_cmulC (c * ecoef 1) uK3)) (ucs_cmulC (c * c * ecoef 2) uK2))
    (ucs_cmulC (c * c * c) uFK) uA hM
  have s2 := rint_add (ucs_add uK4 (ucs_cmulC (c * ecoef 1) uK3)) (ucs_cmulC (c * c * ecoef 2) uK2)
    (ucs_add (ucs_add uK4 (ucs_cmulC (c * ecoef 1) uK3)) (ucs_cmulC (c * c * ecoef 2) uK2)) hM
  have s3 := rint_add uK4 (ucs_cmulC (c * ecoef 1) uK3) (ucs_add uK4 (ucs_cmulC (c * ecoef 1) uK3)) hM
  have m3 := rint_cmul (c * ecoef 1) uK3 (ucs_cmulC (c * ecoef 1) uK3) hM
  have m2 := rint_cmul (c * c * ecoef 2) uK2 (ucs_cmulC (c * c * ecoef 2) uK2) hM
  have m1 := rint_cmul (c * c * c) uFK (ucs_cmulC (c * c * c) uFK) hM
  have k4 := rint_K4 hM hM1 hx1 hx2 hy1 hy2 uK4
  have k3 := rint_K3 hM hM1 hx1 hx2 hy1 hy2 uK3
  have k2 := rint_K2 hM hM1 hx1 hx2 hy1 hy2 uK2
  have cif := rect_cif (F := rsF c) (fun e => hF.eF e) hF.uF hF.der (fun z hz => hF.bF z hz) (fun z hz => hF.bF' z hz) hM1
    (px := 0) (py := 0) (C := 0) (by decide) (by decide) r (fun z hz => hz) hM (fun z hz => rxin_box hM hz) hx1 hx2 hy1 hy2 uFK
  have e0 : Eqv (rsF c (ctr 0 0)) (rsS3c 0) := eqv_trans (rsS3Ent.eF (CE.eqv [c] (e1 := .add (.mul (.var 0) (.const 0)) (.const 0))
    (e2 := .const 0) (fun v => by ceringR) (fun v => by ceringR))) rsS3_zero
  refine eqv_trans s1 (eqv_trans (add_respects (eqv_trans s2 (add_respects (eqv_trans s3 (add_respects (eqv_refl _) m3))
    m2)) m1) ?_)
  exact res_fin_alg c (ecoef 1) (ecoef 2) (rsS3c 0) _ _ _ k4 (k3 |> fun h => h) k2 |> fun h =>
    eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans cif (mul_respects (eqv_refl _) e0)))) h

end Res

end Cx

end TDLean.Constructive
