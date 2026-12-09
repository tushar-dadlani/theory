import TDLean.Millennium.BSDRVZJ2

/-!
# Route T, M1 (J3), part 1: the whole-line integrand glued from the two half-lines, choice-free

For a table `c` with a left package `L : ClsLeft sc c hc` (`L.f(u) = e^{−u} Ψ_c(−u)` for `u ≥ 0`), the glued
function

  `G(u) = H(u) + L.f(u⁻) − L.f(0)`,  `H = HvPE sc c hc 1` (`H(u) = e^{u⁺} Ψ_c(u⁺)`), `u⁻ = (−u)⁺`

(**`jlG`**) is locally uniformly continuous (**`jlG_locuc`**), decays on both sides (**`jlG_decay`**, a sign case
split through `R.le_cases`), equals `eᵘ Φ_c(u − ℓ)` everywhere (**`jlG_eq`**), and its line integral is the
whole-line integral of the class package (**`jlG_LInt`**: `∫_ℝ G = JlinePE sc c hc L`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-! ## 1. Small facts -/

theorem jl_le0 {X Y : Cx} (e : Eqv X Y) : R.Le (norm (X + -Y)) (R.ofQ 0) :=
  R.le_of_eqv (R.eqv_trans (norm_respects (add_respects e (eqv_refl _))) (norm_zero_eqv (Cx.add_neg _)))

/-- `(−u)⁺ = 0` for `u ≥ 0`. -/
theorem jl_rpos_neg {u : R} (hu : R.Le (R.ofQ 0) u) : R.Eqv (R.rpos (-u)) (R.ofQ 0) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
    (R.eqv_trans (Constructive.R.abs_neg_eqv u) (R.abs_of_nonneg hu))))
    (RE.eqv [u] (e1 := .mul (.const (invSucc 1)) (.add (.neg (.var 0)) (.var 0))) (e2 := .const 0) fun v => by qrv)

theorem jl_rpos_nn {u : R} (hu : R.Le (R.ofQ 0) u) : R.Eqv (R.rpos (- -u)) u :=
  R.eqv_trans (R.rpos_respects (RE.eqv [u] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrv))
    (R.rpos_of_nonneg hu)

theorem jl_one_mul (u : R) : Eqv (oneB * ofR u) (ofR u) :=
  ⟨RE.eqv [u] (e1 := .add (.mul (.const (mq 1)) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .var 0)
      fun v => by qrv,
   RE.eqv [u] (e1 := .add (.mul (.const (mq 1)) (.const 0)) (.mul (.const 0) (.var 0))) (e2 := .const 0)
      fun v => by qrv⟩

theorem jl_neg_neg (u : R) : Eqv (-(ofR (-u))) (ofR u) :=
  ⟨RE.eqv [u] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrv,
   RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrv⟩

theorem jl_neg_neg' (u : R) : Eqv (-(ofR u)) (ofR (-u)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrv⟩

theorem jl_alg1 (H X Y : Cx) (e : Eqv X Y) : Eqv ((H + X) + -Y) H :=
  eqv_trans (add_respects (add_respects (eqv_refl _) e) (eqv_refl _))
    (CE.eqv [H, Y] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0)
      (fun _ => by cering) (fun _ => by cering))

theorem jl_alg2 (H F Y : Cx) (e : Eqv H Y) : Eqv ((H + F) + -Y) F :=
  eqv_trans (add_respects (add_respects e (eqv_refl _)) (eqv_refl _))
    (CE.eqv [Y, F] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
      (fun _ => by cering) (fun _ => by cering))

/-! ## 2. The glued integrand -/

section Glue

variable {sc : ScaleE} {c : ℕ → ℤ} {B : ℕ} {hc : CBd c B} (L : ClsLeft sc c hc)

/-- The right half `H(u) = e^{u⁺} Ψ_c(u⁺)`. -/
abbrev jlH (sc : ScaleE) (c : ℕ → ℤ) {B : ℕ} (hc : CBd c B) : R → Cx := HvPE sc c hc oneB (norm_le_cxM oneB)

/-- **The glued whole-line integrand** `G(u) = H(u) + L.f((−u)⁺) − L.f(0)`. -/
def jlG (u : R) : Cx := (jlH sc c hc u + L.f (R.rpos (-u))) + -L.f (R.ofQ 0)

/-- The modulus of `H`. -/
abbrev jlωH (sc : ScaleE) (c : ℕ → ℤ) (B : ℕ) : ℕ → ℕ → ℕ :=
  fun A k => ωS (thBcωPE sc c oneB) (dμ (2 * B * KPE sc (cxM oneB)) 0 (3 * k + 2)) A (3 * k + 2)

/-- The modulus of `G`. -/
abbrev jlω : ℕ → ℕ → ℕ :=
  fun A k => (jlωH sc c B A (2 * (2 * k + 1) + 1) + L.ω A (2 * (2 * k + 1) + 1)) + 0

/-- The decay constant of `H`. -/
abbrev jlKH (sc : ScaleE) (B : ℕ) : ℕ := 2 * B * KPE sc (cxM oneB) * (0 + 2)

/-- The decay constant of `G`. -/
abbrev jlK : ℕ := jlKH sc B + L.K

theorem jlH_locuc : LocUC (jlH sc c hc) (jlωH sc c B) := HvP_locucE sc c hc oneB (norm_le_cxM oneB)

theorem jlH_rdecay : RDecay (jlH sc c hc) (jlKH sc B) := HvP_rdecayE sc c hc oneB (norm_le_cxM oneB)

theorem jlG_locuc : LocUC (jlG L) (jlω L) := by
  have h := locuc_add (locuc_add (jlH_locuc (sc := sc) (c := c) (hc := hc)) (locuc_neg (locuc_rpos L.hU)))
    (locuc_const (-L.f (R.ofQ 0)))
  exact h

theorem jlG_resp {x y : R} (h : R.Eqv x y) : Eqv (jlG L x) (jlG L y) := locuc_respects (jlG_locuc L) h

/-- `H(u) = H(u⁺)`. -/
theorem jlH_rpos (u : R) : Eqv (jlH sc c hc u) (jlH sc c hc (R.rpos u)) :=
  dLim_congr _ _ fun m => locuc_respects (thBcP_locucE sc c oneB m) (R.eqv_symm (R.rpos_of_nonneg (R.rpos_nonneg u)))

/-- `H(0) = L.f(0) = Φ_c(−ℓ)`. -/
theorem jlH_zero : Eqv (jlH sc c hc (R.ofQ 0)) (L.f (R.ofQ 0)) := by
  refine eqv_trans (HvP_splitE sc hc oneB (norm_le_cxM oneB) (R.le_refl _)) (eqv_symm (eqv_trans (L.eq _ (R.le_refl _)) ?_))
  unfold PsiPE
  refine mul_respects (exp_respects (eqv_trans (jl_neg_neg' _) (eqv_symm (jl_one_mul _)))) (MCx.Phi_respects _ _ ?_)
  exact RE.eqv [sc.ℓ] (e1 := .add (.neg (.const 0)) (.neg (.var 0))) (e2 := .add (.const 0) (.neg (.var 0))) fun v => by qrv

/-- **The right half**: `G(u) = H(u)` for `u ≥ 0`. -/
theorem jlG_pos {u : R} (hu : R.Le (R.ofQ 0) u) : Eqv (jlG L u) (jlH sc c hc u) :=
  jl_alg1 _ _ _ (locuc_respects L.hU (jl_rpos_neg hu))

/-- **The left half**: `G(−u) = L.f(u)` for `u ≥ 0`. -/
theorem jlG_neg {u : R} (hu : R.Le (R.ofQ 0) u) : Eqv (jlG L (-u)) (L.f u) := by
  refine eqv_trans (add_respects (add_respects (eqv_refl _) (locuc_respects L.hU (jl_rpos_nn hu))) (eqv_refl _)) ?_
  exact jl_alg2 _ _ _ (eqv_trans (jlH_rpos (-u)) (eqv_trans (locuc_respects jlH_locuc (jl_rpos_neg hu)) (jlH_zero L)))

theorem jl_le_abs_pos {n : ℕ} {u : R} (hn : R.Le (R.ofQ (mq n)) (R.abs u)) (hu : R.Le (R.ofQ 0) u) :
    R.Le (R.ofQ (mq n)) u := R.le_trans hn (R.le_of_eqv (R.abs_of_nonneg hu))

theorem jl_le_abs_neg {n : ℕ} {u : R} (hn : R.Le (R.ofQ (mq n)) (R.abs u)) (hu : R.Le u (R.ofQ 0)) :
    R.Le (R.ofQ (mq n)) (-u) := R.le_trans hn (R.le_of_eqv (abs_of_nonpos' hu))

theorem jl_nonneg_neg {u : R} (hu : R.Le u (R.ofQ 0)) : R.Le (R.ofQ 0) (-u) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrv)) (R.neg_le_neg hu)

theorem jl_nn (u : R) : R.Eqv (- -u) u := RE.eqv [u] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrv

theorem jl_K_le (K1 K2 n : ℕ) : R.Le (R.ofQ (mq K1) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n)
    (R.ofQ (mq (K1 + K2)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
  R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_right _ _)))) (R.rpow_nonneg _ n)

theorem jl_K_le' (K1 K2 n : ℕ) : R.Le (R.ofQ (mq K2) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n)
    (R.ofQ (mq (K1 + K2)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
  R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_left _ _)))) (R.rpow_nonneg _ n)

/-- **Two-sided decay** of the glued integrand. -/
theorem jlG_decay : TDecay (jlG L) (jlK L) := by
  intro n u hn
  refine R.le_cases u (fun hneg => ?_) (fun hpos => ?_)
  · have e : Eqv (jlG L u) (L.f (-u)) :=
      eqv_trans (jlG_resp L (R.eqv_symm (jl_nn u))) (jlG_neg L (jl_nonneg_neg hneg))
    have b : R.Le (norm (L.f (-u))) (R.ofQ (mq L.K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
      L.hD n _ (jl_le_abs_neg hn hneg)
    exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans b (jl_K_le' (jlKH sc B) L.K n))
  · have e : Eqv (jlG L u) (jlH sc c hc u) := jlG_pos L hpos
    have b : R.Le (norm (jlH sc c hc u)) (R.ofQ (mq (jlKH sc B)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
      jlH_rdecay n u (jl_le_abs_pos hn hpos)
    exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans b (jl_K_le (jlKH sc B) L.K n))

/-- **The glued integrand is `eᵘ Φ_c(u − ℓ)`** for every `u`. -/
theorem jlG_eq (u : R) : Eqv (jlG L u) (exp (ofR u) * MCx.Phi c hc (u + -sc.ℓ)) := by
  refine eqv_of_norm_sub (R.le_cases u (fun hneg => jl_le0 ?_) (fun hpos => jl_le0 ?_))
  · refine eqv_trans (jlG_resp L (R.eqv_symm (jl_nn u))) (eqv_trans (jlG_neg L (jl_nonneg_neg hneg))
      (eqv_trans (L.eq _ (jl_nonneg_neg hneg)) (mul_respects (exp_respects (jl_neg_neg u))
        (MCx.Phi_respects _ _ (R.add_respects (jl_nn u) (R.eqv_refl _))))))
  · refine eqv_trans (jlG_pos L hpos) (eqv_trans (HvP_splitE sc hc oneB (norm_le_cxM oneB) hpos) ?_)
    exact mul_respects (exp_respects (jl_one_mul u)) (eqv_refl _)

/-- **The line integral of the glued integrand is the whole-line class integral.** -/
theorem jlG_LInt : Eqv (LInt (jlG L) (jlG_locuc L) (jlG_decay L)) (JlinePE sc c hc L) := by
  unfold LInt JlinePE ClsLeft.val IvCPE IvPE
  exact add_respects (HInt_congr_nonneg _ _ _ _ fun u hu => jlG_pos L hu)
    (HInt_congr_nonneg _ _ _ _ fun u hu => jlG_neg L hu)

end Glue

end TDLean.Millennium.BSD.RVZ

-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_le0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_le0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_rpos_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_rpos_neg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_rpos_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_rpos_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_one_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_one_mul

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_neg_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_neg_neg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_neg_neg'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_neg_neg'

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_alg1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_alg1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_alg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_alg2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlH

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlG

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlωH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlωH

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlω

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlKH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlKH

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlK

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlH_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlH_locuc

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlH_rdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlH_rdecay

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlG_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlG_locuc

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlG_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlG_resp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlH_rpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlH_rpos

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlH_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlH_zero

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlG_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlG_pos

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlG_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlG_neg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_le_abs_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_le_abs_pos

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_le_abs_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_le_abs_neg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_nonneg_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_nonneg_neg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_K_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_K_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_K_le'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_K_le'

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlG_decay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlG_decay

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlG_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlG_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlG_LInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlG_LInt
