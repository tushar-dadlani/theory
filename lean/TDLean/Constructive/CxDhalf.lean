/-
  TDLean.Constructive.CxDhalf -- **D30 (Selberg): the two halves of `∫|k|²`**.

  * `pos_dyad` (W528) for any `k` with `|k|² = |Km|²` on `[0, x_{J+1}]` (`Cx.dyad_k`).
  * The clamped kernel `k = K·m_h` (W500): on `[0, S]`, **`|k(x)|² = |K_y(x)·m_h(x)|²`** (`Cx.kmol_pos_pt`), and
    **`|k(−x)|² = |K_{−y}(x)·m_h(−x)|²`** (`Cx.kmol_neg_pt`, via W529).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxKneg

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`pos_dyad` for any `k` with `|k|² = |Km|²` on `[0, x_{J+1}]`.** -/
theorem dyad_k {k K m : R → Cx} {M M' : Nat} {ω1 ω2 ωk : Nat → Nat} {ωw : Nat → Nat → Nat}
    (hkk : UCI (fun u => k u * conj (k u)) M' ωk)
    (hk : UCI (fun u => (K u * m u) * conj (K u * m u)) M ω1)
    (hke : ∀ x y, R.Eqv x y → Eqv ((K x * m x) * conj (K x * m x)) ((K y * m y) * conj (K y * m y)))
    (hK0 : UCI (fun u => K u * conj (K u)) M ω2)
    (hKw : ∀ e, UCI (fun u => ofR (wv e u) * (K u * conj (K u))) M (ωw e))
    (hwe : ∀ e x y, R.Eqv x y → Eqv (ofR (wv e x) * (K x * conj (K x))) (ofR (wv e y) * (K y * conj (K y))))
    (hM : 1 ≤ M) (N0 J S0 : Nat) (hS0 : Pmd N0 (J + 1) + 1 < S0) (hS0M : S0 ≤ M) (hXM' : Pmd N0 (J + 1) + 1 ≤ M') {H : R}
    (hm0 : ∀ u, R.Le (R.ofQ 0) u → R.Le u (R.ofQ (mq (Pmd N0 0 + 1))) → R.Le (norm (m u)) H)
    (hmx : ∀ u, R.Le (R.ofQ (mq (Pmd N0 0 + 1))) u → R.Le u (R.ofQ (mq (Pmd N0 (J + 1) + 1))) →
      R.Le (R.abs u * norm (m u)) (R.ofQ (mq 8)))
    (T : Nat → R) (hT : ∀ j, j ≤ J → R.Le (intI _ (hKw (Pmd N0 j)) (zero_abs_le M) (mq_abs_le' hS0M)).re (T j))
    (heq : ∀ q, Q.Le 0 q → Q.Le q (mq (Pmd N0 (J + 1) + 1)) →
      Eqv (k (R.ofQ q) * conj (k (R.ofQ q))) ((K (R.ofQ q) * m (R.ofQ q)) * conj (K (R.ofQ q) * m (R.ofQ q)))) :
    R.Le (intI _ hkk (zero_abs_le M') (mq_abs_le' hXM')).re
      (H * H * (intI _ hK0 (zero_abs_le M) (mq_abs_le' (Pmd_bd hS0 hS0M (Nat.zero_le _)))).re +
        R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) * (R.ofQ (mq 64 * mq eN1) * T j)) J) :=
  R.le_of_eqv_of_le (intI_congr_on hkk hk (zero_abs_le M') (mq_abs_le' hXM') (zero_abs_le M)
    (mq_abs_le' (Pmd_bd hS0 hS0M (Nat.le_refl _))) (ofInt_nonneg _) heq).1
    (pos_dyad hk hke hK0 hKw hwe hM N0 J S0 hS0 hS0M hm0 hmx T hT)

section Kh
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)

/-- **`|k(x)|² = |K_y(x)·m_h(x)|²` on `[−S, S]`.** -/
theorem kmol_pos_pt (yq : Q) (c θ : Nat → Nat → R) (N S : Nat) (hq : Q) (hbS : Q.Le (Q.abs hq) (mq S)) {u : R}
    (h1 : R.Le (R.ofQ (-(mq S))) u) (h2 : R.Le u (R.ofQ (mq S))) :
    Eqv (kmol A hy0 hcos yq c θ N S hq hbS u * conj (kmol A hy0 hcos yq c θ N S hq hbS u))
      ((Kmol A hy0 hcos yq c θ N u * mhS S hq hbS (clM S u)) * conj (Kmol A hy0 hcos yq c θ N u * mhS S hq hbS (clM S u))) :=
  mulconj_resp (mul_respects (Kmol_resp A hy0 hcos yq c θ N (R.clampQ_eqv h1 h2)) (eqv_refl _))

include hy hm hA hy1 in
/-- **`|k(−x)|² = |K_{−y}(x)·m_h(−x)|²` on `[0, S]`.** -/
theorem kmol_neg_pt (yq : Q) (hyq : Q.Le (Q.abs (-yq)) y1) (β : Nat → R) (N S : Nat) (hq : Q) (hbS : Q.Le (Q.abs hq) (mq S))
    {Rb : Nat} (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb))) (hSA : S + Rb ≤ A') {u : R}
    (h0 : R.Le (R.ofQ 0) u) (h2 : R.Le u (R.ofQ (mq S))) :
    Eqv (kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N S hq hbS (R.ofQ 0 + -u) *
        conj (kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N S hq hbS (R.ofQ 0 + -u)))
      ((Kmol A hy0 hcos (-yq) (cMol β) (fun a b => θab a b) N u * mhS S hq hbS (clM S (R.ofQ 0 + -u))) *
        conj (Kmol A hy0 hcos (-yq) (cMol β) (fun a b => θab a b) N u * mhS S hq hbS (clM S (R.ofQ 0 + -u)))) := by
  have en : R.Eqv (R.ofQ 0 + -u) (-u) := RE.eqv [u] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
    fun _ => by simp only [RE.ev]; qeqA
  have l1 : R.Le (R.ofQ (-(mq S))) (R.ofQ 0 + -u) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq S)))
    (e2 := .neg (.const (mq S))) fun _ => Q.eqv_refl _)) (R.le_trans (R.neg_le_neg h2) (R.le_of_eqv (R.eqv_symm en)))
  have l2 : R.Le (R.ofQ 0 + -u) (R.ofQ (mq S)) := R.le_trans (R.le_of_eqv en) (R.le_trans (R.neg_le_neg h0)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by
      simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA)) (mq_nn S)))
  have hu : R.Le (R.abs u) (R.ofQ (mq S)) := R.le_of_eqv_of_le (R.abs_of_nonneg h0) h2
  have hx : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (u + θab a b)) (R.ofQ (mq A')) := fun a b ha hb =>
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hu (hθ a b ha hb))
      (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega))))
  refine mulconj_resp (mul_respects ?_ (eqv_refl _))
  exact eqv_trans (Kmol_resp A hy0 hcos yq _ _ N (R.eqv_trans (R.clampQ_eqv l1 l2) en))
    (Kmol_negM A hy0 hcos hy hm hA hy1 yq hyq β N u hx)

end Kh

end Cx

end TDLean.Constructive
