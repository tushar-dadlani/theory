/-
  TDLean.Constructive.CxKwbd -- **D24 (Selberg): from `|K₂|²` to `|K|²`, ε-weighted**.

  * Each θ-term is a constant times `e^{x/4}exp(a eˣ)` (`Cx.vTm_eE`), so the truncated θ-part `K₂` has an explicit modulus
    (`Cx.K2N_uci`).
  * `K = (K + K₂) − K₂` and `K + K₂ = K₁ − K₃` (W517), so by the weighted parallelogram inequality (W523)
    **`Re∫_a^b e^{−εx/2}|K|² ≤ 2B²(b − a) + 2Re∫_a^b e^{−εx/2}|K₂|²`** on `[a, b] ⊆ [0, ∞)` whenever
    `‖K₁‖ + ‖K₃‖ ≤ B` there (`Cx.K_wbd`); the generic form is `Cx.para_bd`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxUciBd

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **A θ-term is a constant times `e^{x/4}exp(a eˣ)`.** -/
theorem vTm_eE (c θ : R) (n : Nat) (y x : R) :
    Eqv (vTm c θ n y x) (ofR c * (exp ⟨R.ofQ (invSucc 3) * -θ, R.ofQ (invSucc 3) * y⟩ *
      eE (ofR (R.ofQ (invSucc 3))) (-(ofR (alF n θ) * cis y)) x)) := by
  refine mul_respects (eqv_refl _) (eqv_trans (tm4_line n (x + -θ) y) (eqv_symm (eqv_trans (eqv_symm (exp_add _ _)) ?_)))
  refine exp_respects ?_
  have hZ : R.Eqv (R.exp (R.Lm n + (x + -θ))) (alF n θ * R.exp x) := R.eqv_trans (R.exp_respects (RE.eqv [R.Lm n, x, θ]
    (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 2)))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun _ => by
      simp only [RE.ev]; qeqA)) (R.exp_add _ _)
  have hE := exp_ofR x
  refine ⟨R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_symm hZ) (R.eqv_refl _)))),
    R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_symm hZ) (R.eqv_refl _))))⟩
  · refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (mul_respects (eqv_refl _) hE).1)) ?_
    exact RE.eqv [x, θ, y, alF n θ, R.exp x, R.cos y, R.sin y]
      (e1 := .add (.mul (.const (invSucc 3)) (.neg (.var 1))) (.add (.add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
        (.add (.mul (.neg (.add (.mul (.var 3) (.var 5)) (.neg (.mul (.const 0) (.var 6))))) (.var 4))
          (.neg (.mul (.neg (.add (.mul (.var 3) (.var 6)) (.mul (.const 0) (.var 5)))) (.const 0))))))
      (e2 := .add (.mul (.const (invSucc 3)) (.add (.var 0) (.neg (.var 1)))) (.neg (.mul (.mul (.var 3) (.var 4)) (.var 5))))
      fun _ => by simp only [RE.ev]; qeqA
  · refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (mul_respects (eqv_refl _) hE).2)) ?_
    exact RE.eqv [x, θ, y, alF n θ, R.exp x, R.cos y, R.sin y]
      (e1 := .add (.mul (.const (invSucc 3)) (.var 2)) (.add (.add (.mul (.const (invSucc 3)) (.const 0)) (.mul (.const 0) (.var 0)))
        (.add (.mul (.neg (.add (.mul (.var 3) (.var 5)) (.neg (.mul (.const 0) (.var 6))))) (.const 0))
          (.mul (.neg (.add (.mul (.var 3) (.var 6)) (.mul (.const 0) (.var 5)))) (.var 4)))))
      (e2 := .add (.mul (.const (invSucc 3)) (.var 2)) (.neg (.mul (.mul (.var 3) (.var 4)) (.var 6))))
      fun _ => by simp only [RE.ev]; qeqA

/-- The modulus of one θ-term. -/
abbrev ωVT (c θ : R) (n : Nat) (y : R) (S : Nat) : Nat → Nat :=
  fun k => ωEU (ofR (R.ofQ (invSucc 3))) (-(ofR (alF n θ) * cis y)) S
    (cxM (exp ⟨R.ofQ (invSucc 3) * -θ, R.ofQ (invSucc 3) * y⟩) * (cxM (ofR c) * (k + 1) + 1))

theorem vTm_uci (c θ : R) (n : Nat) (y : R) {S : Nat} (h1S : 1 ≤ S) : UCI (vTm c θ n y) S (ωVT c θ n y S) := by
  have h0 := eE_uci' (ofR (R.ofQ (invSucc 3))) (-(ofR (alF n θ) * cis y)) h1S
  have h1 := uci_cmul (exp ⟨R.ofQ (invSucc 3) * -θ, R.ofQ (invSucc 3) * y⟩) h0
  have h2 := uci_cmul (ofR c) h1
  have h3 := uci_congr h2 (fun x => eqv_symm (vTm_eE c θ n y x))
  exact h3

/-- **The truncated θ-part `K₂` has an explicit modulus.** -/
theorem K2N_uci (yq : Q) (c θ : Nat → Nat → R) (N N1 : Nat) {S : Nat} (h1S : 1 ≤ S) :
    UCI (K2N yq c θ N N1) S
      (ωDS (fun a => ωDS (fun b => ωDS (fun n => ωVT (c a b) (θ a b) n (R.ofQ yq) S) N1) N) N) :=
  uci_dsum (fun a => uci_dsum (fun b => uci_dsum (fun n => vTm_uci (c a b) (θ a b) n (R.ofQ yq) h1S) N1) N) N

/-- **`Re∫f ≤ C(b − a)`** from `0 ≤ Re f ≤ C` on `[a, b]`. -/
theorem intI_re_le_c {f : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω) (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b) {C : R}
    (hlo : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le (R.ofQ 0) (f y).re)
    (hhi : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le (f y).re C) :
    R.Le (intI f h ha hb).re (C * R.ofQ (Q.abs (b - a))) := by
  have hn : UCI (fun x => -f x) M ω := uci_neg h
  have g := intI_re_ge hn hM ha hb hab (c := -C) (C := R.ofQ 0) (fun y h1 h2 => R.neg_le_neg (hhi y h1 h2))
    (fun y h1 h2 => R.le_trans (R.neg_le_neg (hlo y h1 h2)) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0))
      (e2 := .const 0) fun _ => by simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA)))
  have e := (intI_neg h hn ha hb).1
  refine R.le_trans (R.le_of_eqv (RE.eqv [(intI f h ha hb).re] (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun _ => by
    simp only [RE.ev]; qeqA)) (R.le_trans (R.neg_le_neg (R.le_trans g (R.le_of_eqv e))) (R.le_of_eqv ?_))
  exact RE.eqv [C, R.ofQ (Q.abs (b - a))] (e1 := .neg (.mul (.neg (.var 0)) (.var 1))) (e2 := .mul (.var 0) (.var 1))
    fun _ => by simp only [RE.ev]; qeqA

theorem addneg_back (K v : Cx) : Eqv ((K + v) + -v) K :=
  ⟨RE.eqv [K.re, v.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA,
   RE.eqv [K.im, v.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA⟩

/-- **`Re∫ρ|K|² ≤ 2B(b − a) + 2Re∫ρ|v|²`** when `Re ρ|K + v|² ≤ B` on `[a, b]`. -/
theorem para_bd {ρ : R → R} {K v : R → Cx} {M : Nat} {ωρ ω1 ω2 : Nat → Nat} (hρ : UCI (fun x => ofR (ρ x)) M ωρ)
    (hρ0 : ∀ x, R.Le (R.ofQ 0) (ρ x)) (hK : UCI K M ω1) (hv : UCI v M ω2) (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b) {B : R}
    (hB : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le (ofR (ρ y) * ((K y + v y) * conj (K y + v y))).re B) :
    R.Le (intI (fun x => ofR (ρ x) * (K x * conj (K x))) (uci_mulB hρ (uci_sqB hK)) ha hb).re
      (R.ofQ (mq 2) * (B * R.ofQ (Q.abs (b - a))) +
        R.ofQ (mq 2) * (intI (fun x => ofR (ρ x) * (v x * conj (v x))) (uci_mulB hρ (uci_sqB hv)) ha hb).re) := by
  have hu := uci_add hK hv
  have hL := uci_mulB hρ (uci_sqB (uci_add hu (uci_neg hv)))
  have P := para_int hρ hρ0 hu hv hM ha hb hab hL
  have e := intI_congr (uci_mulB hρ (uci_sqB hK)) hL ha hb ha hb (fun x => mul_respects (eqv_refl _)
    (mul_respects (eqv_symm (addneg_back (K x) (v x))) (conj_resp (eqv_symm (addneg_back (K x) (v x))))))
  have hU := intI_re_le_c (uci_mulB hρ (uci_sqB hu)) hM ha hb hab (C := B)
    (fun y _ _ => re_ofR_sq_nonneg _ (hρ0 y) (K y + v y)) hB
  refine R.le_of_eqv_of_le e.1 (R.le_trans P (R.add_le_add (R.mul_le_mul_left' (mq_nn 2) hU) (R.le_refl _)))

/-- **`Re(ρ|z|²) ≤ B²`** for `0 ≤ ρ ≤ 1`, `‖z‖ ≤ B`. -/
theorem wsq_le {ρ : R} (h0 : R.Le (R.ofQ 0) ρ) (h1 : R.Le ρ (R.ofQ 1)) {z : Cx} {Bk : R} (hz : R.Le (norm z) Bk) :
    R.Le (ofR ρ * (z * conj z)).re (Bk * Bk) := by
  refine R.le_of_eqv_of_le (R.eqv_trans (RE.eqv [ρ, (z * conj z).re, (z * conj z).im]
    (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (e2 := .mul (.var 0) (.var 1)) fun _ => by
      simp only [RE.ev]; qeqA) (R.mul_respects (R.eqv_refl _) (mulconj_re z))) ?_
  refine R.le_trans (rmul_le2 h1 (normSq_le_sq z) (R.ofQ_le (by decide))
    (R.add_nonneg' (R.mul_self_nonneg _) (R.mul_self_nonneg _))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm z * norm z] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun _ => by
    simp only [RE.ev]; qeqA)) (rmul_le2 hz hz (R.le_trans (norm_nonneg z) hz) (norm_nonneg z))

theorem dec_back (p q r : Cx) : Eqv ((p + -(q + r)) + q) (p + -r) :=
  ⟨RE.eqv [p.re, q.re, r.re] (e1 := .add (.add (.var 0) (.neg (.add (.var 1) (.var 2)))) (.var 1))
    (e2 := .add (.var 0) (.neg (.var 2))) fun _ => by simp only [RE.ev]; qeqA,
   RE.eqv [p.im, q.im, r.im] (e1 := .add (.add (.var 0) (.neg (.add (.var 1) (.var 2)))) (.var 1))
    (e2 := .add (.var 0) (.neg (.var 2))) fun _ => by simp only [RE.ev]; qeqA⟩

section Kw
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
/-- **From `|K₂|²` to `|K|²`, ε-weighted**: on `[a, b] ⊆ [0, ∞)` with `‖K₁‖ + ‖K₃‖ ≤ B`,
  `Re∫e^{−εx/2}|K|² ≤ 2B²(b − a) + 2Re∫e^{−εx/2}|K₂|²`. -/
theorem K_wbd (e : Nat) (yq : Q) (c θ : Nat → Nat → R) (N N1 : Nat) {M : Nat} (hM : 1 ≤ M) {ωK : Nat → Nat}
    (hK : UCI (Kmol A hy0 hcos yq c θ N) M ωK) {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (hab : Q.Le a b) (ha0 : Q.Le 0 a) {Bk : R}
    (hBk : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) →
      R.Le (norm (K1f yq c θ N y) + norm (K3T A hy0 hcos yq c θ N N1 y)) Bk) :
    R.Le (intI (fun x => ofR (wv e x) * (Kmol A hy0 hcos yq c θ N x * conj (Kmol A hy0 hcos yq c θ N x)))
        (uci_mulB (rexp_uci' (-(hqe e)) hM) (uci_sqB hK)) ha hb).re
      (R.ofQ (mq 2) * (Bk * Bk * R.ofQ (Q.abs (b - a))) +
        R.ofQ (mq 2) * (intI (fun x => ofR (wv e x) * (K2N yq c θ N N1 x * conj (K2N yq c θ N N1 x)))
          (uci_mulB (rexp_uci' (-(hqe e)) hM) (uci_sqB (K2N_uci yq c θ N N1 hM))) ha hb).re) := by
  refine para_bd (rexp_uci' (-(hqe e)) hM) (wv_nonneg e) hK (K2N_uci yq c θ N N1 hM) hM ha hb hab (fun y h1 h2 => ?_)
  have hy : R.Le (R.ofQ 0) y := R.le_trans (R.ofQ_le ha0) h1
  have ez := eqv_trans (add_respects (Kmol_dec A hy0 hcos yq c θ N N1 y) (eqv_refl (K2N yq c θ N N1 y)))
    (dec_back _ _ (K3T A hy0 hcos yq c θ N N1 y))
  refine wsq_le (wv_nonneg e y) (wv_le_one e hy) (R.le_of_eqv_of_le (norm_respects ez) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _))) (hBk y h1 h2))))

end Kw

end Cx

end TDLean.Constructive
