import TDLean.Constructive.CxHardyBot
import TDLean.Core.Ring

/-!
# Hardy G7a: geometric block bounds

`|∫_p^{p+d(L+1)} f| ≤ 4d·g₀` when `|f| ≤ gᵢ` on the `i`-th block of length `d` and `2gᵢ₊₁ ≤ gᵢ`
(and the mirror image on the left).  This lets a bound that decays like `e^{−|s|/4}` be integrated
over `[1, U+1]` with a constant independent of `U`.
-/

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem mq_lt {x y : Nat} (h : x < y) : Q.Lt (mq x) (mq y) := by
  unfold Q.Lt mq ofInt; simp only []; push_cast; omega

theorem negmq_ltN {x y : Nat} (h : x < y) : Q.Lt (-mq y) (-mq x) := by
  unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; push_cast; omega

theorem negmq_abs_le' {n M : Nat} (h : n ≤ M) : Q.Le (Q.abs (-mq n)) (mq M) :=
  Q.le_trans (negmq_abs_le n) (by unfold Q.Le mq ofInt; simp only []; push_cast; omega)

theorem mq_sub_abs (p d : Nat) : Q.Eqv (Q.abs (mq (p + d) - mq p)) (mq d) := by
  have e : Q.Eqv (mq (p + d) - mq p) (mq d) := by
    unfold Q.Eqv mq ofInt; show (_ + -_ : Q).num * _ = _ * ((_ + -_ : Q).den : Int)
    simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  exact Q.eqv_trans (Q.abs_respects e) (Q.abs_of_nonneg (ofInt_nonneg _))

theorem negmq_sub_abs (p d : Nat) : Q.Eqv (Q.abs (-mq p - -mq (p + d))) (mq d) := by
  have e : Q.Eqv (-mq p - -mq (p + d)) (mq d) := by
    unfold Q.Eqv mq ofInt; show (_ + -_ : Q).num * _ = _ * ((_ + -_ : Q).den : Int)
    simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  exact Q.eqv_trans (Q.abs_respects e) (Q.abs_of_nonneg (ofInt_nonneg _))

theorem geoB_comb {g0 g1 X D : R} (hX : R.Eqv X D) (hD : R.Le (R.ofQ 0) D) (hg : R.Le (g1 + g1) g0) :
    R.Le ((g0 * X + g0 * X) + (R.ofQ (mq 4) * D) * g1) ((R.ofQ (mq 4) * D) * g0) := by
  have k : R.Le (D * (g1 + g1)) (D * g0) := R.mul_le_mul_left' hD hg
  have e1 : R.Eqv ((g0 * X + g0 * X) + (R.ofQ (mq 4) * D) * g1) ((g0 * D + g0 * D) + R.ofQ (mq 2) * (D * (g1 + g1))) :=
    R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) hX) (R.mul_respects (R.eqv_refl _) hX)) (R.eqv_refl _))
      (RE.eqv [g0, g1, D] (e1 := .add (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))) (.mul (.mul (.const (mq 4)) (.var 2)) (.var 1)))
        (e2 := .add (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))) (.mul (.const (mq 2)) (.mul (.var 2) (.add (.var 1) (.var 1)))))
        fun v => by simp only [RE.ev]; qeq)
  have e2 : R.Eqv ((g0 * D + g0 * D) + R.ofQ (mq 2) * (D * g0)) ((R.ofQ (mq 4) * D) * g0) :=
    RE.eqv [g0, D] (e1 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.const (mq 2)) (.mul (.var 1) (.var 0))))
      (e2 := .mul (.mul (.const (mq 4)) (.var 1)) (.var 0)) fun v => by simp only [RE.ev]; qeq
  exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) k))
    (R.le_of_eqv e2))

theorem geoB_base {g0 X D : R} (hX : R.Eqv X D) (hD : R.Le (R.ofQ 0) D) (hg : R.Le (R.ofQ 0) g0) :
    R.Le (g0 * X + g0 * X) ((R.ofQ (mq 4) * D) * g0) := by
  have e : R.Eqv (g0 * X + g0 * X) ((g0 * X + g0 * X) + (R.ofQ (mq 4) * D) * R.ofQ 0) :=
    RE.eqv [g0, X, D] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.mul (.const (mq 4)) (.var 2)) (.const 0)))
      fun v => by simp only [RE.ev]; qeq
  have h00 : R.Le (R.ofQ 0 + R.ofQ 0) g0 :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)) hg
  exact R.le_trans (R.le_of_eqv e) (geoB_comb hX hD h00)

/-- **Right blocks**: `|∫_p^q f| ≤ 4d·g₀` for `q = p + d(L+1)`, `|f| ≤ gᵢ` on `[p+di, p+d(i+1)]`, `2gᵢ₊₁ ≤ gᵢ`. -/
theorem intI_geoR {f : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω) (hfe : ∀ x y, R.Eqv x y → Eqv (f x) (f y))
    {d : Nat} (hd : 1 ≤ d) :
    ∀ (L p q : Nat) (g : Nat → R) (hq : q = p + d * (L + 1)) (hqM : q ≤ M),
      (∀ i, R.Le (R.ofQ 0) (g i)) → (∀ i, R.Le (g (i + 1) + g (i + 1)) (g i)) →
      (∀ i, i ≤ L → ∀ y, R.Le (R.ofQ (mq (p + d * i))) y → R.Le y (R.ofQ (mq (p + d * (i + 1)))) → R.Le (norm (f y)) (g i)) →
      R.Le (norm (intI f h (mq_abs_le' (show p ≤ M by subst hq; omega)) (mq_abs_le' hqM))) ((R.ofQ (mq 4) * R.ofQ (mq d)) * g 0)
  | 0, p, q, g, hq, hqM, hg0, _, hB => by
    have hq' : q = p + d := by rw [hq]; iring
    have hpq : p < q := by omega
    have b := intI_bound_on h (mq_abs_le' (show p ≤ M by omega)) (mq_abs_le' hqM) (Q.le_of_lt (mq_lt hpq)) (hg0 0)
      (fun y h1 h2 => hB 0 (Nat.le_refl _) y (by rw [show p + d * 0 = p by iring]; exact h1) (by rw [hq] at h2; exact h2))
    have hX : Q.Eqv (Q.abs (mq q - mq p)) (mq d) := by rw [hq']; exact mq_sub_abs p d
    exact R.le_trans b (geoB_base (R.ofQ_eqv hX) (R.ofQ_le (ofInt_nonneg _)) (hg0 0))
  | L + 1, p, q, g, hq, hqM, hg0, hg, hB => by
    have e2 : d * (L + 1 + 1) = d * (L + 1) + d := by iring
    have hpd : p + d ≤ M := by omega
    have hlt1 : Q.Lt (mq p) (mq (p + d)) := mq_lt (by omega)
    have hlt2 : Q.Lt (mq (p + d)) (mq q) := mq_lt (by have : 1 ≤ d * (L + 1) := Nat.mul_pos hd (Nat.succ_pos L); omega)
    have s := intI_split h hfe (mq_abs_le' (show p ≤ M by omega)) (mq_abs_le' hpd) (mq_abs_le' hqM) hlt1 hlt2
    have b1 := intI_bound_on h (mq_abs_le' (show p ≤ M by omega)) (mq_abs_le' hpd) (Q.le_of_lt hlt1) (hg0 0)
      (fun y h1 h2 => hB 0 (Nat.zero_le _) y (by rw [show p + d * 0 = p by iring]; exact h1)
        (by rw [show p + d * (0 + 1) = p + d by iring]; exact h2))
    have ih := intI_geoR h hfe hd L (p + d) q (fun i => g (i + 1)) (by rw [hq]; iring) hqM (fun i => hg0 _) (fun i => hg _)
      (fun i hi y h1 h2 => hB (i + 1) (by omega) y (by rw [show p + d * (i + 1) = p + d + d * i by iring]; exact h1)
        (by rw [show p + d * (i + 1 + 1) = p + d + d * (i + 1) by iring]; exact h2))
    exact R.le_of_eqv_of_le (norm_respects s) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add b1 ih)
      (geoB_comb (R.ofQ_eqv (mq_sub_abs p d)) (R.ofQ_le (ofInt_nonneg _)) (hg 0))))

/-- **Left blocks**: the mirror image on `[−q, −p]`. -/
theorem intI_geoL {f : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω) (hfe : ∀ x y, R.Eqv x y → Eqv (f x) (f y))
    {d : Nat} (hd : 1 ≤ d) :
    ∀ (L p q : Nat) (g : Nat → R) (hq : q = p + d * (L + 1)) (hqM : q ≤ M),
      (∀ i, R.Le (R.ofQ 0) (g i)) → (∀ i, R.Le (g (i + 1) + g (i + 1)) (g i)) →
      (∀ i, i ≤ L → ∀ y, R.Le (R.ofQ (-mq (p + d * (i + 1)))) y → R.Le y (R.ofQ (-mq (p + d * i))) → R.Le (norm (f y)) (g i)) →
      R.Le (norm (intI f h (negmq_abs_le' hqM) (negmq_abs_le' (show p ≤ M by subst hq; omega)))) ((R.ofQ (mq 4) * R.ofQ (mq d)) * g 0)
  | 0, p, q, g, hq, hqM, hg0, _, hB => by
    have hq' : q = p + d := by rw [hq]; iring
    have hpq : p < q := by omega
    have b := intI_bound_on h (negmq_abs_le' hqM) (negmq_abs_le' (show p ≤ M by omega)) (Q.le_of_lt (negmq_ltN hpq)) (hg0 0)
      (fun y h1 h2 => hB 0 (Nat.le_refl _) y (by rw [hq] at h1; exact h1) (by rw [show p + d * 0 = p by iring]; exact h2))
    have hX : Q.Eqv (Q.abs (-mq p - -mq q)) (mq d) := by rw [hq']; exact negmq_sub_abs p d
    exact R.le_trans b (geoB_base (R.ofQ_eqv hX) (R.ofQ_le (ofInt_nonneg _)) (hg0 0))
  | L + 1, p, q, g, hq, hqM, hg0, hg, hB => by
    have e2 : d * (L + 1 + 1) = d * (L + 1) + d := by iring
    have hpd : p + d ≤ M := by omega
    have hlt1 : Q.Lt (-mq (p + d)) (-mq p) := negmq_ltN (by omega)
    have hlt2 : Q.Lt (-mq q) (-mq (p + d)) := negmq_ltN (by have : 1 ≤ d * (L + 1) := Nat.mul_pos hd (Nat.succ_pos L); omega)
    have s := intI_split h hfe (negmq_abs_le' hqM) (negmq_abs_le' hpd) (negmq_abs_le' (show p ≤ M by omega)) hlt2 hlt1
    have b1 := intI_bound_on h (negmq_abs_le' hpd) (negmq_abs_le' (show p ≤ M by omega)) (Q.le_of_lt hlt1) (hg0 0)
      (fun y h1 h2 => hB 0 (Nat.zero_le _) y (by rw [show p + d * (0 + 1) = p + d by iring]; exact h1)
        (by rw [show p + d * 0 = p by iring]; exact h2))
    have ih := intI_geoL h hfe hd L (p + d) q (fun i => g (i + 1)) (by rw [hq]; iring) hqM (fun i => hg0 _) (fun i => hg _)
      (fun i hi y h1 h2 => hB (i + 1) (by omega) y (by rw [show p + d * (i + 1 + 1) = p + d + d * (i + 1) by iring]; exact h1)
        (by rw [show p + d * (i + 1) = p + d + d * i by iring]; exact h2))
    exact R.le_of_eqv_of_le (norm_respects s) (R.le_trans (norm_add_le _ _) (R.le_trans (R.le_of_eqv (RE.eqv [norm (intI f h (negmq_abs_le' hqM) (negmq_abs_le' hpd)), norm (intI f h (negmq_abs_le' hpd) (negmq_abs_le' (show p ≤ M by omega)))]
        (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qring))
      (R.le_trans (R.add_le_add b1 ih) (geoB_comb (R.ofQ_eqv (negmq_sub_abs p d)) (R.ofQ_le (ofInt_nonneg _)) (hg 0)))))

theorem geo_exp {K : R} (hK : R.Le (R.ofQ 0) K) (i : Nat) :
    R.Le (K * R.exp (-R.ofQ (mq (i + 1))) + K * R.exp (-R.ofQ (mq (i + 1)))) (K * R.exp (-R.ofQ (mq i))) := by
  have e1 : R.Eqv (R.exp (-R.ofQ (mq (i + 1)))) (R.exp (-R.ofQ (mq i)) * R.exp (-R.ofQ 1)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq (i + 1)))) (e2 := .add (.neg (.const (mq i))) (.neg (.const 1)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))
      (R.exp_add _ _)
  have e0 : R.Eqv (R.exp (-R.ofQ 1) * R.exp (R.ofQ 1)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .add (.neg (.const 1)) (.const 1))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide)) R.exp_zero)
  have two : R.Le (R.exp (-R.ofQ 1) * (R.ofQ 1 + R.ofQ 1)) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) (R.one_add_le_exp (R.ofQ_le (by decide)))) (R.le_of_eqv e0)
  have hK' : R.Le (R.ofQ 0) (K * R.exp (-R.ofQ (mq i))) := R.mul_nonneg hK (R.exp_nonneg _)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) e1) (R.mul_respects (R.eqv_refl _) e1)) ?_))
    (R.le_trans (R.mul_le_mul_left' hK' two) (R.le_of_eqv ?_))
  · exact RE.eqv [K, R.exp (-R.ofQ (mq i)), R.exp (-R.ofQ 1)]
      (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 0) (.mul (.var 1) (.var 2))))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.add (.const 1) (.const 1)))) fun v => by simp only [RE.ev]; qeq
  · exact RE.eqv [K * R.exp (-R.ofQ (mq i))] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq

theorem exp_block {i : Nat} {y : R} (hy : R.Le (R.ofQ (mq (1 + 4 * i))) y) :
    R.Le (R.exp (-(R.ofQ (invSucc 3) * y))) (R.exp (-R.ofQ (mq i))) := by
  refine R.exp_mono (R.neg_le_neg ?_)
  refine R.le_trans (R.ofQ_le (show Q.Le (mq i) (invSucc 3 * mq (1 + 4 * i)) by
    unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; omega))
    (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hy))

/-- **Five pieces**: `|∫_{−q}^{q} f| ≤ 36B_f + 4ξB_n` from `|f| ≤ Bₙ` on `[−ξ, ξ]`, `≤ B_f` on `ξ ≤ |y| ≤ 1`, and
  `≤ B_f e^{−i}` on the blocks `1 + 4i ≤ |y| ≤ 1 + 4(i+1)`, `q = 1 + 4(L+1)`. -/
theorem split5_bd {f : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω) (hfe : ∀ x y, R.Eqv x y → Eqv (f x) (f y))
    {q L : Nat} (hq : q = 1 + 4 * (L + 1)) (hqM : q ≤ M) {ξ : Q} (hξ0 : Q.Lt 0 ξ) (hξ1 : Q.Lt ξ (mq 1)) {Bn Bf : R}
    (hBn : R.Le (R.ofQ 0) Bn) (hBf : R.Le (R.ofQ 0) Bf)
    (hN : ∀ y, R.Le (R.ofQ (-ξ)) y → R.Le y (R.ofQ ξ) → R.Le (norm (f y)) Bn)
    (hR1 : ∀ y, R.Le (R.ofQ ξ) y → R.Le y (R.ofQ (mq 1)) → R.Le (norm (f y)) Bf)
    (hL1 : ∀ y, R.Le (R.ofQ (-mq 1)) y → R.Le y (R.ofQ (-ξ)) → R.Le (norm (f y)) Bf)
    (hR : ∀ i, i ≤ L → ∀ y, R.Le (R.ofQ (mq (1 + 4 * i))) y → R.Le y (R.ofQ (mq (1 + 4 * (i + 1)))) →
      R.Le (norm (f y)) (Bf * R.exp (-R.ofQ (mq i))))
    (hL : ∀ i, i ≤ L → ∀ y, R.Le (R.ofQ (-mq (1 + 4 * (i + 1)))) y → R.Le y (R.ofQ (-mq (1 + 4 * i))) →
      R.Le (norm (f y)) (Bf * R.exp (-R.ofQ (mq i)))) :
    R.Le (norm (intI f h (negmq_abs_le' hqM) (mq_abs_le' hqM))) (R.ofQ (mq 36) * Bf + (R.ofQ (mq 4) * R.ofQ ξ) * Bn) := by
  have h1M : 1 ≤ M := by omega
  have h1q : 1 < q := by omega
  have hξa : Q.Le (Q.abs ξ) (mq M) := Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_of_lt hξ0)))
    (Q.le_trans (Q.le_of_lt hξ1) (by unfold Q.Le mq ofInt; simp only []; push_cast; omega))
  have hnξa : Q.Le (Q.abs (-ξ)) (mq M) := Q.le_trans (Q.le_of_eqv (abs_neg ξ)) hξa
  have l2 : Q.Lt (-ξ) ξ := by
    unfold Q.Lt at hξ0 ⊢; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hξ0 ⊢
    have := ξ.den_pos_int
    have e1 : -ξ.num * (ξ.den : Int) = -(ξ.num * ξ.den) := by iring
    have : 0 < ξ.num * (ξ.den : Int) := Int.mul_pos (by omega) this
    omega
  have s1 := intI_split h hfe (negmq_abs_le' hqM) (negmq_abs_le' h1M) (mq_abs_le' hqM) (negmq_ltN h1q)
    (Q.lt_trans (q_neg_lt hξ1) (Q.lt_trans l2 (Q.lt_trans hξ1 (mq_lt h1q))))
  have s2 := intI_split h hfe (negmq_abs_le' h1M) hnξa (mq_abs_le' hqM) (q_neg_lt hξ1) (Q.lt_trans l2 (Q.lt_trans hξ1 (mq_lt h1q)))
  have s3 := intI_split h hfe hnξa hξa (mq_abs_le' hqM) l2 (Q.lt_trans hξ1 (mq_lt h1q))
  have s4 := intI_split h hfe hξa (mq_abs_le' h1M) (mq_abs_le' hqM) hξ1 (mq_lt h1q)
  have hge := fun i => R.mul_nonneg hBf (R.exp_nonneg (-R.ofQ (mq i)))
  have bL := intI_geoL h hfe (show 1 ≤ 4 by omega) L 1 q (fun i => Bf * R.exp (-R.ofQ (mq i))) hq hqM hge (fun i => geo_exp hBf i)
    hL
  have bR := intI_geoR h hfe (show 1 ≤ 4 by omega) L 1 q (fun i => Bf * R.exp (-R.ofQ (mq i))) hq hqM hge (fun i => geo_exp hBf i)
    hR
  have b1 := intI_bound_on h (negmq_abs_le' h1M) hnξa (Q.le_of_lt (q_neg_lt hξ1)) hBf hL1
  have b2 := intI_bound_on h hnξa hξa (Q.le_of_lt l2) hBn hN
  have b3 := intI_bound_on h hξa (mq_abs_le' h1M) (Q.le_of_lt hξ1) hBf hR1
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans s1 (add_respects (eqv_refl _) (eqv_trans s2 (add_respects (eqv_refl _)
    (eqv_trans s3 (add_respects (eqv_refl _) s4))))))) ?_
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add bL (R.le_trans (norm_add_le _ _) (R.add_le_add b1
    (R.le_trans (norm_add_le _ _) (R.add_le_add b2 (R.le_trans (norm_add_le _ _) (R.add_le_add b3 bR))))))) ?_)
  have u1 : R.Le (R.ofQ (Q.abs (-ξ - -mq 1))) (R.ofQ 1) := R.ofQ_le (Q.abs_le_of_bounds (by
    unfold Q.Lt at hξ0; unfold Q.Le mq ofInt; show (_ + -_ : Q).num * _ ≤ _ * ((_ + -_ : Q).den : Int)
    simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hξ0 ⊢; push_cast at hξ0 ⊢; omega) (by
    unfold Q.Lt at hξ1; unfold Q.Le; unfold mq ofInt at hξ1 ⊢; show _ * ((_ + -_ : Q).den : Int) ≤ (_ + -_ : Q).num * _
    simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] at hξ1 ⊢
    push_cast at hξ1 ⊢; omega))
  have u3 : R.Le (R.ofQ (Q.abs (mq 1 - ξ))) (R.ofQ 1) := R.ofQ_le (Q.abs_le_of_bounds (by
    unfold Q.Lt at hξ0; unfold Q.Le mq ofInt; show (_ + -_ : Q).num * _ ≤ _ * ((_ + -_ : Q).den : Int)
    simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hξ0 ⊢; push_cast at hξ0 ⊢; omega) (by
    unfold Q.Lt at hξ1; unfold Q.Le; unfold mq ofInt at hξ1 ⊢; show _ * ((_ + -_ : Q).den : Int) ≤ (_ + -_ : Q).num * _
    simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] at hξ1 ⊢
    push_cast at hξ1 ⊢; omega))
  have u2 : R.Eqv (R.ofQ (Q.abs (ξ - -ξ))) (R.ofQ (mq 2) * R.ofQ ξ) := by
    have e : Q.Eqv (ξ - -ξ) (mq 2 * ξ) := by
      unfold Q.Eqv mq ofInt; show (_ + -_ : Q).num * _ = _ * ((_ + -_ : Q).den : Int)
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring
    have h2 : Q.Le 0 (mq 2 * ξ) := by
      unfold Q.Lt at hξ0; unfold Q.Le mq ofInt; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl] at hξ0 ⊢; push_cast at hξ0 ⊢; omega
    exact R.eqv_trans (R.ofQ_eqv (Q.eqv_trans (Q.abs_respects e) (Q.abs_of_nonneg h2))) (ofQ_mul2 _ _)
  have e0 : R.Eqv (R.exp (-R.ofQ (mq 0))) (R.ofQ 1) :=
    R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq 0))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)) R.exp_zero
  have m1 := R.mul_le_mul_left' hBf u1
  have m3 := R.mul_le_mul_left' hBf u3
  have k0 : R.Eqv ((R.ofQ (mq 4) * R.ofQ (mq 4)) * (Bf * R.exp (-R.ofQ (mq 0)))) ((R.ofQ (mq 4) * R.ofQ (mq 4)) * (Bf * R.ofQ 1)) :=
    R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) e0)
  have k2 : R.Eqv (Bn * R.ofQ (Q.abs (ξ - -ξ))) (Bn * (R.ofQ (mq 2) * R.ofQ ξ)) := R.mul_respects (R.eqv_refl _) u2
  refine R.le_trans (R.add_le_add (R.le_of_eqv k0) (R.add_le_add (R.add_le_add m1 m1) (R.add_le_add
    (R.add_le_add (R.le_of_eqv k2) (R.le_of_eqv k2)) (R.add_le_add (R.add_le_add m3 m3) (R.le_of_eqv k0))))) (R.le_of_eqv ?_)
  exact RE.eqv [Bf, Bn, R.ofQ ξ]
    (e1 := .add (.mul (.mul (.const (mq 4)) (.const (mq 4))) (.mul (.var 0) (.const 1))) (.add (.add (.mul (.var 0) (.const 1))
      (.mul (.var 0) (.const 1))) (.add (.add (.mul (.var 1) (.mul (.const (mq 2)) (.var 2))) (.mul (.var 1) (.mul (.const (mq 2)) (.var 2))))
      (.add (.add (.mul (.var 0) (.const 1)) (.mul (.var 0) (.const 1))) (.mul (.mul (.const (mq 4)) (.const (mq 4))) (.mul (.var 0) (.const 1)))))))
    (e2 := .add (.mul (.const (mq 36)) (.var 0)) (.mul (.mul (.const (mq 4)) (.var 2)) (.var 1))) fun v => by simp only [RE.ev]; qeq

end Cx

end TDLean.Constructive
