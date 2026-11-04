/-
  TDLean.Constructive.CxSegPt -- **W723: the model along the segment, pointwise** (sharp Turing sides, part 6).

  For `p = Π_{inner}(u − a) · Π_{outer}(u − b)` the pointwise lower bound of `|p|` on the segment that the
  Poisson–Jensen bound integrates, in `exp` form (no logarithm of a root is ever taken):
  * `Cx.ns_prodL_low`: `(1 − e)² e^{2 Re g} ≤ |Π_B (1 − ub)|²` when `‖Φ − 1‖ ≤ e ≤ 1` (`g = Σ_B S_K(ub)`);
  * `Cx.linX_low`: hence `(1 − e)² |Π_X(−b)|² e^{2 Re g_X(u)} ≤ |Π_X (u − b)|²`, `g_X` the truncated logarithm over the
    inverses of `X` -- the same bound for the far roots and for the near roots away from the segment;
  * `Cx.inner_sq`: for a root `a` close to the segment, `q` within `δ` of `Re a`, `ρ² ≤ |u − a|²` and
    `δ + ρ' ≤ λρ`: **`(|t − q| + ρ')² ≤ (1 + λ)² |u − a|²`** at `u = t` real (`2|u − a|² ≥ s² + ρ² ≥ 2sρ`,
    `s = |Re(u − a)|`): the loss is the factor `1 + λ`, not the `2` of `Cx.Ysq_le`;
  * `Cx.sumIn`, `Cx.sumIn_exp`: over the inner roots, `e^{2 Σ (log(|t − q_a| + ρ') − L_λ)} ≤ |Π (t − a)|²` for
    `(1 + λ)² ≤ e^{2L_λ}`;
  * **`Cx.segM_pt`**: `e^{2(S + P + Re g − η)} ≤ |p(u)|²` from `e^{2S} ≤ |Π_{inner}(u − a)|²`,
    `e^{2P} ≤ |Π_{outer}(−b)|²`, `‖Φ − 1‖ ≤ e` and `(1 − e)² e^{2η} ≥ 1`;
  * `Cx.swKc_re_sum`: `Σ_j Re H_j[c] = 0` for `K < 2^m` (no constant term in the kernel), which turns the constant `Λ`
    of `Cx.bl_poisson` into `N D Λ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBlPoisson
import TDLean.Constructive.CxLogSharp
import TDLean.Constructive.CxPolyLowAsm

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Products through the truncated logarithm -/

/-- **`(1 − e)² e^{2 Re g} ≤ |h|²`** for `h = Π_B (1 − ub)`, `g = Σ_B S_K(ub)`, `‖Π Φ_K(ub) − 1‖ ≤ e ≤ 1`. -/
theorem ns_prodL_low {K : Nat} {B : List Cx} {u : Cx} {e : Q} (he : Q.Le e 1)
    (hΦ : R.Le (norm (phiL K B u + -ofR (R.ofQ 1))) (R.ofQ e)) :
    R.Le (R.ofQ ((1 + -e) * (1 + -e)) * R.exp ((gLs K B u).re + (gLs K B u).re)) (normSq (prodL B u)) := by
  have hE : Eqv (exp (-(gLs K B u)) * exp (gLs K B u)) (ofR (R.ofQ 1)) :=
    eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects (bl_negneg _)) exp_zero)
  have h1 : Eqv (prodL B u) (phiL K B u * exp (gLs K B u)) :=
    eqv_trans (ru_m1 _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hE)) (eqv_trans (bl_inv _ _ _)
      (mul_respects (phiL_eq K B u) (eqv_refl _))))
  have h2 : R.Eqv (normSq (prodL B u)) (normSq (phiL K B u) * R.exp ((gLs K B u).re + (gLs K B u).re)) :=
    R.eqv_trans (normSq_respects h1) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_exp _)))
  have hre : R.Le (R.ofQ (1 + -e)) (phiL K B u).re := by
    have a1 := R.le_trans (R.le_trans (R.neg_le_abs _) (abs_re_le _)) hΦ
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (1 + -e)) (e2 := .add (.const 1) (.neg (.const e)))
      fun v => Q.eqv_refl _)
      (R.le_of_le_of_eqv (R.add_le_add (R.le_refl (R.ofQ 1)) (R.neg_le_neg a1)) ?_)
    exact RE.eqv [(phiL K B u).re] (e1 := .add (.const 1) (.neg (.neg (.add (.var 0) (.neg (.const 1))))))
      (e2 := .var 0) fun v => by qringc
  have he0 : Q.Le 0 (1 + -e) := Q.sub_nonneg' he
  have hΦ2 : R.Le (R.ofQ ((1 + -e) * (1 + -e))) (normSq (phiL K B u)) :=
    R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (rmul_le2 hre hre (R.le_trans (R.ofQ_le he0) hre)
      (R.ofQ_le he0)) (ns_ge_re2 _))
  exact R.le_of_le_of_eqv (R.mul_le_mul_nonneg hΦ2 (R.exp_nonneg _)) (R.eqv_symm h2)

/-- **`(1 − e)² |Π_X(−b)|² e^{2 Re g_X(u)} ≤ |Π_X(u − b)|²`**, `g_X = Σ_{b ∈ X} S_K(u/b)`. -/
theorem linX_low {X : List Cx} {k : Nat} (hk : ∀ a, a ∈ X → R.Le (R.ofQ (invSucc k)) (normSq a)) {K : Nat} {u : Cx}
    {e : Q} (he : Q.Le e 1) (hΦ : R.Le (norm (phiL K (invL k X hk) u + -ofR (R.ofQ 1))) (R.ofQ e)) :
    R.Le (R.ofQ ((1 + -e) * (1 + -e)) * normSq (prodLin X (ofR (R.ofQ 0))) *
      R.exp ((gLs K (invL k X hk) u).re + (gLs K (invL k X hk) u).re)) (normSq (prodLin X u)) := by
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (ns_far_split hk u))
  refine R.le_of_eqv_of_le (RE.eqv [normSq (prodLin X (ofR (R.ofQ 0))),
      R.exp ((gLs K (invL k X hk) u).re + (gLs K (invL k X hk) u).re)]
    (e1 := .mul (.mul (.const ((1 + -e) * (1 + -e))) (.var 0)) (.var 1))
    (e2 := .mul (.var 0) (.mul (.const ((1 + -e) * (1 + -e))) (.var 1))) fun v => by qringc)
    (R.mul_le_mul_left' (normSq_nn _) (ns_prodL_low he hΦ))

/-! ## The whole model -/

theorem exp_four (S P g η : R) :
    R.Eqv (R.exp ((S + P + g + -η) + (S + P + g + -η)) * R.exp (η + η))
      (R.exp (S + S) * R.exp (P + P) * R.exp (g + g)) := by
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [S, P, g, η]
    (e1 := .add (.add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.neg (.var 3)))
      (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.neg (.var 3)))) (.add (.var 3) (.var 3)))
    (e2 := .add (.add (.add (.var 0) (.var 0)) (.add (.var 1) (.var 1))) (.add (.var 2) (.var 2))) fun v => by qringc)) ?_)
  exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.eqv_refl _))

/-- **The model along the segment**: `e^{2(S + P + Re g − η)} ≤ |p(u)|²` for `p = Π_{inner} · Π_X`, from
  `e^{2S} ≤ |Π_{inner}(u − a)|²`, `e^{2P} ≤ |Π_X(−b)|²`, `‖Φ − 1‖ ≤ e ≤ 1` over the inverses of `X`, and
  `(1 − e)² e^{2η} ≥ 1`. -/
theorem segM_pt {p Li X : List Cx} {u : Cx} (hp : Eqv (peval p u) (prodLin Li u * prodLin X u)) {k : Nat}
    (hk : ∀ a, a ∈ X → R.Le (R.ofQ (invSucc k)) (normSq a)) {K : Nat} {e : Q} (he : Q.Le e 1)
    (hΦ : R.Le (norm (phiL K (invL k X hk) u + -ofR (R.ofQ 1))) (R.ofQ e)) {S P η : R}
    (hS : R.Le (R.exp (S + S)) (normSq (prodLin Li u))) (hP : R.Le (R.exp (P + P)) (normSq (prodLin X (ofR (R.ofQ 0)))))
    (hη : R.Le (R.ofQ 1) (R.ofQ ((1 + -e) * (1 + -e)) * R.exp (η + η))) :
    R.Le (R.exp ((S + P + (gLs K (invL k X hk) u).re + -η) + (S + P + (gLs K (invL k X hk) u).re + -η)))
      (normSq (peval p u)) := by
  generalize hg : (gLs K (invL k X hk) u).re = g at hΦ ⊢
  have hL := linX_low hk he hΦ
  rw [hg] at hL
  have E0 := R.exp_nonneg ((S + P + g + -η) + (S + P + g + -η))
  have c0 : R.Le (R.ofQ 0) (R.ofQ ((1 + -e) * (1 + -e))) := R.ofQ_le (Q.mul_self_nonneg _)
  have s1 := R.mul_le_mul_left' E0 hη
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp ((S + P + g + -η) + (S + P + g + -η))] (e1 := .var 0)
    (e2 := .mul (.var 0) (.const 1)) fun v => by qringc)) (R.le_trans s1 ?_)
  have e4 := exp_four S P g η
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.exp ((S + P + g + -η) + (S + P + g + -η)), R.exp (η + η)]
    (e1 := .mul (.var 0) (.mul (.const ((1 + -e) * (1 + -e))) (.var 1)))
    (e2 := .mul (.const ((1 + -e) * (1 + -e))) (.mul (.var 0) (.var 1))) fun v => by qringc)
    (R.mul_respects (R.eqv_refl _) e4))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (S + S), R.exp (P + P), R.exp (g + g)]
    (e1 := .mul (.const ((1 + -e) * (1 + -e))) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
    (e2 := .mul (.var 0) (.mul (.mul (.const ((1 + -e) * (1 + -e))) (.var 1)) (.var 2))) fun v => by qringc)) ?_
  have i1 : R.Le (R.ofQ ((1 + -e) * (1 + -e)) * R.exp (P + P) * R.exp (g + g))
      (R.ofQ ((1 + -e) * (1 + -e)) * normSq (prodLin X (ofR (R.ofQ 0))) * R.exp (g + g)) :=
    R.mul_le_mul_nonneg (R.mul_le_mul_left' c0 hP) (R.exp_nonneg _)
  refine R.le_trans (rmul_le2 hS (R.le_trans i1 hL) (normSq_nn _)
    (R.mul_nonneg (R.mul_nonneg c0 (R.exp_nonneg _)) (R.exp_nonneg _))) ?_
  exact R.le_of_eqv (R.eqv_symm (R.eqv_trans (normSq_respects hp) (normSq_mul _ _)))

/-! ## Roots close to the segment -/

/-- **`(|t − q| + ρ')² ≤ (1 + λ)² |t − a|²`** for `|Re a − q| ≤ δ`, `ρ² ≤ |t − a|²` and `δ + ρ' ≤ λρ`. -/
theorem inner_sq {a : Cx} {t q δ ρ ρ' lam : Q} (hq : R.Le (R.abs (a.re + -R.ofQ q)) (R.ofQ δ)) (hρ0 : Q.Le 0 ρ)
    (hρ'0 : Q.Le 0 ρ') (hl0 : Q.Le 0 lam) (hρ : R.Le (R.ofQ ρ * R.ofQ ρ) (normSq (ofR (R.ofQ t) + -a)))
    (hl : Q.Le (δ + ρ') (lam * ρ)) :
    R.Le ((R.abs (R.ofQ t + -R.ofQ q) + R.ofQ ρ') * (R.abs (R.ofQ t + -R.ofQ q) + R.ofQ ρ'))
      (R.ofQ ((1 + lam) * (1 + lam)) * normSq (ofR (R.ofQ t) + -a)) := by
  have hre : R.Eqv (ofR (R.ofQ t) + -a).re (R.ofQ t + -a.re) := R.eqv_refl _
  have hs2 : R.Le (R.abs (ofR (R.ofQ t) + -a).re * R.abs (ofR (R.ofQ t) + -a).re) (normSq (ofR (R.ofQ t) + -a)) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg (R.mul_self_nonneg _)))
      (re_sq_le_ns _)
  have e1 : R.Eqv (R.ofQ t + -R.ofQ q) ((ofR (R.ofQ t) + -a).re + (a.re + -R.ofQ q)) :=
    R.eqv_trans (RE.eqv [a.re] (e1 := .add (.const t) (.neg (.const q)))
      (e2 := .add (.add (.const t) (.neg (.var 0))) (.add (.var 0) (.neg (.const q)))) fun v => by qringc)
      (R.add_respects (R.eqv_symm hre) (R.eqv_refl _))
  have hA : R.Le (R.abs (R.ofQ t + -R.ofQ q)) (R.abs (ofR (R.ofQ t) + -a).re + R.ofQ δ) :=
    R.le_of_eqv_of_le (R.abs_respects e1) (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) hq))
  have hs0 := R.abs_nonneg (ofR (R.ofQ t) + -a).re
  generalize R.abs (ofR (R.ofQ t) + -a).re = s at hs2 hA hs0
  generalize normSq (ofR (R.ofQ t) + -a) = N at hs2 hρ ⊢
  have hAn := R.abs_nonneg (R.ofQ t + -R.ofQ q)
  generalize R.abs (R.ofQ t + -R.ofQ q) = A at hA hAn ⊢
  have hA0 : R.Le (R.ofQ 0) (A + R.ofQ ρ') := R.add_nn hAn (R.ofQ_le hρ'0)
  -- `Y ≤ s + λρ`
  have hY : R.Le (A + R.ofQ ρ') (s + R.ofQ lam * R.ofQ ρ) := by
    refine R.le_trans (R.add_le_add hA (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [s]
      (e1 := .add (.add (.var 0) (.const δ)) (.const ρ')) (e2 := .add (.var 0) (.const (δ + ρ'))) fun v => by qringc))
      (R.add_le_add (R.le_refl _) (R.le_trans (R.ofQ_le hl) (R.le_of_eqv (ofQ_mul2 _ _)))))
  have hsl0 : R.Le (R.ofQ 0) (s + R.ofQ lam * R.ofQ ρ) :=
    R.add_nn hs0 (R.mul_nonneg (R.ofQ_le hl0) (R.ofQ_le hρ0))
  refine R.le_trans (rmul_le2 hY hY hsl0 hA0) ?_
  -- `(s + λρ)² = s² + λ(s² + ρ² − (s − ρ)²) + λ²ρ² ≤ (1 + λ)² N`
  have k1 := R.mul_self_nonneg (s + -R.ofQ ρ)
  refine R.le_trans (R.le_of_eqv (RE.eqv [s] (e1 := .mul (.add (.var 0) (.mul (.const lam) (.const ρ)))
      (.add (.var 0) (.mul (.const lam) (.const ρ))))
    (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.const lam) (.add (.add (.mul (.var 0) (.var 0))
      (.mul (.const ρ) (.const ρ))) (.neg (.mul (.add (.var 0) (.neg (.const ρ))) (.add (.var 0) (.neg (.const ρ))))))))
      (.mul (.const (lam * lam)) (.mul (.const ρ) (.const ρ)))) fun v => by qringc)) ?_
  refine R.le_trans (R.add_le_add (R.add_le_add hs2 (R.mul_le_mul_left' (R.ofQ_le hl0)
    (R.add_le_add (R.add_le_add hs2 hρ) (R.neg_le_neg k1)))) (R.mul_le_mul_left' (R.ofQ_le (Q.mul_self_nonneg lam)) hρ))
    (R.le_of_eqv ?_)
  exact RE.eqv [N] (e1 := .add (.add (.var 0) (.mul (.const lam) (.add (.add (.var 0) (.var 0)) (.neg (.const 0)))))
      (.mul (.const (lam * lam)) (.var 0))) (e2 := .mul (.const ((1 + lam) * (1 + lam))) (.var 0)) fun v => by qringc

/-- **Through `exp`**: `e^{2(log Y − L)} ≤ N` from `Y² ≤ C N`, `C ≤ e^{2L}`, `Y ≥ 1/(c+1)`. -/
theorem inner_exp {c : Nat} {Y N C L : R} (hY : R.Le (R.ofQ (invSucc c)) Y) (h : R.Le (Y * Y) (C * N))
    (hC : R.Le C (R.exp (L + L))) (hN : R.Le (R.ofQ 0) N) :
    R.Le (R.exp ((R.logC c Y + -L) + (R.logC c Y + -L))) N := by
  have eY := exp_logC hY
  have e1 : R.Eqv (R.exp ((R.logC c Y + -L) + (R.logC c Y + -L))) ((Y * Y) * R.exp (-(L + L))) := by
    refine R.eqv_trans (R.exp_respects (RE.eqv [R.logC c Y, L]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.add (.var 0) (.var 0)) (.neg (.add (.var 1) (.var 1)))) fun v => by qringc)) ?_
    exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _) (R.mul_respects eY eY)) (R.eqv_refl _))
  have hE := R.exp_nonneg (-(L + L))
  refine R.le_of_eqv_of_le e1 (R.le_trans (R.mul_le_mul_nonneg h hE)
    (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hC hN) hE) (R.le_of_eqv ?_)))
  refine R.eqv_trans (RE.eqv [R.exp (L + L), N, R.exp (-(L + L))] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) fun v => by qringc) ?_
  exact R.eqv_trans (R.mul_respects (R.exp_mul_exp_neg _) (R.eqv_refl _))
    (RE.eqv [N] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)

/-- `Σ_{a ∈ L} (log(|x − q_a| + ρ') − L_λ)`, `q_a` the `N`-th rational reading of `Re a`. -/
def sumIn (c N : Nat) (ρ' : Q) (Ll : R) : List Cx → R → R
  | [], _ => R.ofQ 0
  | a :: as, x => (lnAbs c (a.re.seq N) ρ' x + -Ll) + sumIn c N ρ' Ll as x

/-- **`e^{2 sumIn} ≤ |Π_{L}(t − a)|²`** when every root is `ρ`-separated from `t`, `1/(N+1) + ρ' ≤ λρ` and
  `(1 + λ)² ≤ e^{2L_λ}`. -/
theorem sumIn_exp {c N : Nat} {t ρ ρ' lam : Q} {Ll : R} (hc : Q.Le (invSucc c) ρ') (hρ0 : Q.Le 0 ρ) (hl0 : Q.Le 0 lam)
    (hl : Q.Le (invSucc N + ρ') (lam * ρ)) (hL : R.Le (R.ofQ ((1 + lam) * (1 + lam))) (R.exp (Ll + Ll))) :
    ∀ Li : List Cx, (∀ a, a ∈ Li → R.Le (R.ofQ ρ * R.ofQ ρ) (normSq (ofR (R.ofQ t) + -a))) →
    R.Le (R.exp (sumIn c N ρ' Ll Li (R.ofQ t) + sumIn c N ρ' Ll Li (R.ofQ t))) (normSq (prodLin Li (ofR (R.ofQ t))))
  | [], _ => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide)) (R.eqv_trans R.exp_zero (R.eqv_symm normSq_one)))
  | a :: as, h => by
    have hρ'0 : Q.Le 0 ρ' := Q.le_trans (invSucc_nonneg c) hc
    have ih := sumIn_exp hc hρ0 hl0 hl hL as fun b hb => h b (List.mem_cons_of_mem a hb)
    have hsq := inner_sq (abs_seq_le' a.re N) hρ0 hρ'0 hl0 (h a List.mem_cons_self) hl
    have hA := inner_exp (logC_ge_clamp hc _) hsq hL (normSq_nn _)
    show R.Le (R.exp (((R.logC c (R.abs (R.ofQ t + -R.ofQ (a.re.seq N)) + R.ofQ ρ') + -Ll) + sumIn c N ρ' Ll as (R.ofQ t)) +
        ((R.logC c (R.abs (R.ofQ t + -R.ofQ (a.re.seq N)) + R.ofQ ρ') + -Ll) + sumIn c N ρ' Ll as (R.ofQ t))))
      (normSq ((ofR (R.ofQ t) + -a) * prodLin as (ofR (R.ofQ t))))
    generalize sumIn c N ρ' Ll as (R.ofQ t) = S at ih ⊢
    generalize R.logC c (R.abs (R.ofQ t + -R.ofQ (a.re.seq N)) + R.ofQ ρ') + -Ll = l at hA ⊢
    refine R.le_of_eqv_of_le (R.eqv_trans (R.exp_respects (RE.eqv [l, S]
      (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (e2 := .add (.add (.var 0) (.var 0)) (.add (.var 1) (.var 1)))
      fun v => by qringc)) (R.exp_add _ _))
      (R.le_of_le_of_eqv (rmul_le2 hA ih (normSq_nn _) (R.exp_nonneg _)) (R.eqv_symm (normSq_mul _ _)))

/-! ## The kernel has mean zero -/

/-- **`Σ_j H_j[c] = 0`** for `K < 2^m`: the kernel has no constant term. -/
theorem swKc_sum (K m : Nat) (hK : K < 2 ^ m) (c : Nat → Cx) :
    Eqv (esum (fun j => swKc K m j c) (2 ^ m)) (ofR (R.ofQ 0)) := by
  refine eqv_trans (eqv_symm (mul_esum' _ _ _)) (eqv_trans (mul_respects (eqv_refl _) ?_) (mul_zero_eqv _))
  refine eqv_trans (esum_swap (fun j l => pow (ωm m) ((2 ^ m - (l + 1)) * j) * c (l + 1)) K (2 ^ m)) ?_
  refine esum_zero' fun l hl => eqv_trans (esum_mul_right _ _ _) (eqv_trans (mul_respects (dft_zero m _ ?_)
    (eqv_refl _)) (zero_mul_eqv _))
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- **`Σ_j Re H_j[c] = 0`**. -/
theorem swKc_re_sum (K m : Nat) (hK : K < 2 ^ m) (c : Nat → Cx) :
    R.Eqv (esum (fun j => ofR (swKc K m j c).re) (2 ^ m)).re (R.ofQ 0) :=
  R.eqv_trans (esum_re_respects (g := fun j => swKc K m j c) fun _ _ => R.eqv_refl _) (swKc_sum K m hK c).1

end Cx

end TDLean.Constructive
