/-
  TDLean.Constructive.CxPairPP -- **D14 (Selberg): one pair of pairs of the kernel**.

  For mollifier pairs `p = (a,b)`, `p′ = (a′,b′)` let `g_p(x) = Σ_{n ≤ N₁}c_pe^{u/4}e^{−λₙeᵘ}` (`u = x − θ_p + iy`) be the
  truncated θ-part of `K`.  Then (W508)
  `e^{−εx/2}g_p ḡ_{p′} = w_{pp′}Σ_{n,n′}e^{(1−ε)x/2}e^{−zeˣ}`, `w_{pp′} = c_pc_{p′}e^{−(θ_p+θ_{p′})/4}` (`Cx.pp_pt`), and splitting
  the double sum into `U = V` (W513) and `U ≠ V` (W510):
  **`|∫₀^{S₀}e^{−εx/2}g_pḡ_{p′} − w_{pp′}∫₀^{S₀}e^{−εx/2}e^{x/2}ψ(e^{x+ℓ})| ≤ |w_{pp′}|(E_diag + E_off)`** (`Cx.pp_int_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDiagB

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The truncated θ-part of the kernel for one mollifier pair. -/
abbrev gTr (c θ y : R) (N1 : Nat) (x : R) : Cx := dsum (fun n => vTm c θ n y x) N1

/-- The pair-of-pairs weight `w = cc′e^{−(θ+θ′)/4}`. -/
abbrev wPP (c c' θ θ' : R) : R := c * c' * R.exp (-(R.ofQ (invSucc 3) * (θ + θ')))

theorem qe_nn (e : Nat) : Q.Le 0 (qe e) := by
  unfold Q.Le qe hqe invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem qe_le1 (e : Nat) : Q.Le (qe e) 1 := by
  unfold Q.Le qe hqe invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem ofR_comm3 (a b : R) (X : Cx) : Eqv (ofR a * (ofR b * X)) (ofR b * (ofR a * X)) :=
  eqv_trans (ofR_mul_assoc _ _ _) (eqv_trans (mul_respects (ofR_respects' (R.mul_comm _ _)) (eqv_refl _))
    (eqv_symm (ofR_mul_assoc _ _ _)))

/-- **`e^{−εx/2}g_pḡ_{p′} = w·Σ_{n,n′}e^{qx}e^{−zeˣ}`.** -/
theorem pp_pt (e : Nat) (c c' θ θ' y : R) (N1 : Nat) (x : R) :
    Eqv (ofR (wv e x) * (gTr c θ y N1 x * conj (gTr c' θ' y N1 x)))
      (ofR (wPP c c' θ θ') * dsum (fun n => dsum (fun n' => eE (ofR (R.ofQ (qe e))) (-zPr n n' θ θ' y) x) N1) N1) := by
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) (conj_dsum _ N1)) (dsum_prod _ _ N1 N1))) ?_
  refine eqv_trans (eqv_symm (dsum_cmul _ _ N1)) (eqv_trans (dsum_congr_le N1 fun n _ =>
    eqv_trans (eqv_symm (dsum_cmul _ _ N1)) (dsum_congr_le N1 fun n' _ => ?_)) (eqv_trans (dsum_congr_le N1 fun n _ =>
      dsum_cmul _ _ N1) (dsum_cmul _ _ N1)))
  exact eqv_trans (mul_respects (eqv_refl _) (pair_prod c c' θ θ' y x n n')) (eqv_trans (ofR_comm3 _ _ _)
    (mul_respects (eqv_refl _) (wv_eE e _ x)))

theorem split_if (P : Prop) [Decidable P] (X : Cx) :
    Eqv X ((if P then X else ofR (R.ofQ 0)) + (if P then ofR (R.ofQ 0) else X)) := by
  by_cases h : P
  · rw [if_pos h, if_pos h]
    exact ⟨RE.eqv [X.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by simp only [RE.ev]; qeqA,
      RE.eqv [X.im] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by simp only [RE.ev]; qeqA⟩
  · rw [if_neg h, if_neg h]
    exact ⟨RE.eqv [X.re] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun _ => by simp only [RE.ev]; qeqA,
      RE.eqv [X.im] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun _ => by simp only [RE.ev]; qeqA⟩

theorem dsum2_split (P : Nat → Nat → Prop) [∀ n n', Decidable (P n n')] (I : Nat → Nat → Cx) (N : Nat) :
    Eqv (dsum (fun n => dsum (fun n' => I n n') N) N)
      (dsum (fun n => dsum (fun n' => if P n n' then I n n' else ofR (R.ofQ 0)) N) N +
        dsum (fun n => dsum (fun n' => if P n n' then ofR (R.ofQ 0) else I n n') N) N) :=
  eqv_trans (dsum_congr_le N fun n _ => eqv_trans (dsum_congr_le N fun n' _ => split_if (P n n') (I n n'))
    (dsum_add' _ _ N)) (dsum_add' _ _ N)

theorem cx3_alg (w D O G : Cx) : Eqv (w * (D + O) + -(w * G)) (w * ((D + -G) + O)) :=
  ⟨RE.eqv [w.re, w.im, D.re, D.im, O.re, O.im, G.re, G.im]
    (e1 := .add (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3) (.var 5)))))
      (.neg (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))))
    (e2 := .add (.mul (.var 0) (.add (.add (.var 2) (.neg (.var 6))) (.var 4)))
      (.neg (.mul (.var 1) (.add (.add (.var 3) (.neg (.var 7))) (.var 5))))) fun _ => by simp only [RE.ev]; qeqA,
   RE.eqv [w.re, w.im, D.re, D.im, O.re, O.im, G.re, G.im]
    (e1 := .add (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4))))
      (.neg (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))))
    (e2 := .add (.mul (.var 0) (.add (.add (.var 3) (.neg (.var 7))) (.var 5)))
      (.mul (.var 1) (.add (.add (.var 2) (.neg (.var 6))) (.var 4)))) fun _ => by simp only [RE.ev]; qeqA⟩

section PP
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
/-- **One pair of pairs**: `|∫₀^{S₀}e^{−εx/2}g_pḡ_{p′} − w∫₀^{S₀}D| ≤ |w|(E_diag + E_off)`. -/
theorem pp_int_bd (e : Nat) {y ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos y)) (hcy : R.Le (R.ofQ 0) (R.cos y))
    (hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin y))) (c c' : R) (a b a' b' N1 : Nat) {S0 S Rb : Nat} (h1S : 1 ≤ S)
    (hS0S : S0 ≤ S) (hℓb : R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb))) (hbox : S + Rb ≤ A) (hRp : 1 ≤ RpP a b a' b' N1)
    {ωD : Nat → Nat} (hD : UCI (Dg A hy0 hcos e (ellPP ℓc a b a' b')) S ωD) {ωP : Nat → Nat}
    (hP : UCI (fun x => ofR (wv e x) * (gTr c (θab a b) y N1 x * conj (gTr c' (θab a' b') y N1 x))) S ωP) :
    R.Le (norm (intI _ hP (mq_abs_le' (Nat.zero_le S)) (mq_abs_le' hS0S) +
      -(ofR (wPP c c' (θab a b) (θab a' b')) * intI (Dg A hy0 hcos e (ellPP ℓc a b a' b')) hD (mq_abs_le' (Nat.zero_le S))
        (mq_abs_le' hS0S))))
      (R.abs (wPP c c' (θab a b) (θab a' b')) *
        ((R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (mq S0 - mq 0)) +
          R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (mq S0 - mq 0))) +
         R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (mq S0 - mq 0))) *
          (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1))))) := by
  have ha : Q.Le (Q.abs (mq 0)) (mq S) := mq_abs_le' (Nat.zero_le S)
  have hb : Q.Le (Q.abs (mq S0)) (mq S) := mq_abs_le' hS0S
  have hF2 : ∀ n n', UCI (eE (ofR (R.ofQ (qe e))) (-zPr n n' (θab a b) (θab a' b') y)) S _ := fun n n' => eE_uci' _ _ h1S
  have hFn : ∀ n, UCI (fun x => dsum (fun n' => eE (ofR (R.ofQ (qe e))) (-zPr n n' (θab a b) (θab a' b') y) x) N1) S _ :=
    fun n => uci_dsum (hF2 n) N1
  have hS2 := uci_dsum hFn N1
  have hW := uci_cmul (ofR (wPP c c' (θab a b) (θab a' b'))) hS2
  have I1 := intI_congr hP hW ha hb ha hb (fun x => pp_pt e c c' (θab a b) (θab a' b') y N1 x)
  have I2 := intI_cmul _ hS2 hW ha hb
  have I3 := intI_dsum hFn ha hb N1
  have I4 : Eqv (dsum (fun n => intI _ (hFn n) ha hb) N1)
      (dsum (fun n => dsum (fun n' => intI _ (hF2 n n') ha hb) N1) N1) :=
    dsum_congr_le N1 fun n _ => intI_dsum (hF2 n) ha hb N1
  have I5 := dsum2_split (fun n n' => Uf n a b' = Uf n' a' b) (fun n n' => intI _ (hF2 n n') ha hb) N1
  have hall : Eqv (intI _ hP ha hb) (ofR (wPP c c' (θab a b) (θab a' b')) *
      (DSP e y a b a' b' N1 h1S hS0S + dsum (fun n => dsum (fun n' => if Uf n a b' = Uf n' a' b then ofR (R.ofQ 0) else
        intI _ (hF2 n n') ha hb) N1) N1)) :=
    eqv_trans I1 (eqv_trans I2 (mul_respects (eqv_refl _) (eqv_trans I3 (eqv_trans I4 I5))))
  have hDB := diag_block A hy0 hcos e hℓc a b a' b' N1 h1S hS0S hℓb hbox hRp hD
  have hOB := offd_block (qe_nn e) (qe_le1 e) hcy hsy a b a' b' N1 h1S ha hb (by unfold Q.Le mq ofInt; decide)
    (show Q.Le (mq 0) (mq S0) by unfold Q.Le mq ofInt; push_cast; omega) hF2
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects hall (eqv_refl _)) (cx3_alg _ _ _ _)))
    (R.le_trans (R.le_of_eqv (norm_ofR_mul _ _)) (R.mul_le_mul_left' (R.abs_nonneg _)
      (R.le_trans (norm_add_le _ _) (R.add_le_add hDB hOB))))

end PP

end Cx

end TDLean.Constructive
